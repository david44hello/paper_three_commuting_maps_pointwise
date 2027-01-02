-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.DenseFibres
public import RigidProducts.Proofs.GeneralRows
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.Singular
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem rank_conj_le (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) :
    (e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv R).toLinearMap.rank ≤
      R.toLinearMap.rank :=
  (LinearMap.rank_comp_le_right (R.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
    e.toLinearEquiv.toLinearMap).trans (LinearMap.rank_comp_le_left _ _)

/-- Conjugation is an isometry taking the entire rank locus onto the corresponding
rank locus in the other space, so it preserves distance to that locus. -/
private theorem approximationNumber_intertwine (j : ℕ) (e : E ≃ₗᵢ[ℂ] F)
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) (h : ∀ x, S (e x) = e (T x)) :
    approximationNumber j S = approximationNumber j T := by
  let C := e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv
  have hi : Isometry C := by
    apply AddMonoidHomClass.isometry_of_norm C
    intro R
    change ‖(e : E →L[ℂ] F).comp (R.comp (e.symm : F →L[ℂ] E))‖ = ‖R‖
    rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  have him : C '' {R : E →L[ℂ] E | R.toLinearMap.rank ≤ j} =
      {R : F →L[ℂ] F | R.toLinearMap.rank ≤ j} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨R, hR, rfl⟩
      exact (rank_conj_le e R).trans hR
    · intro R hR
      exact ⟨C.symm R, (rank_conj_le e.symm R).trans hR, C.apply_symm_apply R⟩
  have he : S = C T := by
    apply ContinuousLinearMap.ext
    intro y
    change S y = e (T (e.symm y))
    simpa only [e.apply_symm_apply] using h (e.symm y)
  unfold approximationNumber
  rw [he, ← him]
  exact Metric.infDist_image hi

end

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Pullback goes from the fibre over the image point to the original fibre. -/
private noncomputable def fibrePull (D : Kernels s) (b : B.Ω)
    (hb : MeasurePreserving X.X.T (D.sec.ν b) (D.sec.ν (B.T b))) :
    Lp ℂ 2 (D.sec.ν (B.T b)) ≃ₗᵢ[ℂ] Lp ℂ 2 (D.sec.ν b) :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ X.X.T hb) (by
    intro v
    have hi := hb.symm X.X.T
    refine ⟨Lp.compMeasurePreserving X.X.T.symm hi v, ?_⟩
    change Lp.compMeasurePreserving X.X.T hb (Lp.compMeasurePreserving X.X.T.symm hi v) = v
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp)

private theorem part_fibrePull (D : Kernels s) (f : X.X.H) :
    ∀ᵐ b ∂B.μ, ∀ hb : MeasurePreserving X.X.T (D.sec.ν b) (D.sec.ν (B.T b)),
      D.sec.part b (X.X.U f) = fibrePull D b hb (D.sec.part (B.T b) f) := by
  have hu := X.ae_law (Lp.coeFn_compMeasurePreserving f X.X.preserves)
  rw [← D.sec_law] at hu
  filter_upwards [D.sec.represent (X.X.U f), hu,
    B.preserves.quasiMeasurePreserving.ae (D.sec.represent f)] with b hg ht hf
  intro hb
  apply Lp.ext
  exact (hg.trans ht).trans ((Lp.coeFn_compMeasurePreserving _ hb).trans
    (hb.quasiMeasurePreserving.ae_eq_comp hf)).symm

/-- Global covariance gives the fibre identity first on a countable dense
family of sections, then everywhere on each of the resulting conull fibres. -/
private theorem fibre_intertwine {D : Kernels s} (A : OperatorLaws D)
    (k : s.total.X.H) (hk : BoundedField D.hs k) :
    let F := A.singular.realise.choose
    ∀ᵐ b ∂B.μ, ∃ e : Lp ℂ 2 (D.sec.ν (B.T b)) ≃ₗᵢ[ℂ] Lp ℂ 2 (D.sec.ν b),
      ∀ v, F b (s.total.X.U k) (e v) = e (F (B.T b) k v) := by
  let F := A.singular.realise.choose
  have act := A.singular.realise.choose_spec.2.2
  have hk' : BoundedField D.hs (s.total.X.U k) := by
    obtain ⟨c, hc⟩ := hk
    exact ⟨c, by simpa only [pow_one] using D.hs.tr_uniform k c 1 hc⟩
  have onPart (f : X.X.H) : ∀ᵐ b ∂B.μ,
      ∀ hb : MeasurePreserving X.X.T (D.sec.ν b) (D.sec.ν (B.T b)),
        F b (s.total.X.U k) (fibrePull D b hb (D.sec.part (B.T b) f)) =
          fibrePull D b hb (F (B.T b) k (D.sec.part (B.T b) f)) := by
    filter_upwards [part_fibrePull D f, part_fibrePull D (D.op k f),
      act _ hk' (X.X.U f), B.preserves.quasiMeasurePreserving.ae (act k hk f)]
      with b hi ho h₁ h₂
    intro hb
    rw [A.covariance.conj k hk f, hi hb, ho hb, h₂] at h₁
    exact h₁.symm
  obtain ⟨f, hd⟩ := D.sec.dense_parts D.sec_law
  have hT := X.law_preserving
  rw [← D.sec_law] at hT
  filter_upwards [hT, B.preserves.quasiMeasurePreserving.ae hd,
    ae_all_iff.mpr fun n => onPart (f n)] with b hb hden hparts
  let e := fibrePull D b hb
  refine ⟨e, fun v => ?_⟩
  refine hden.induction_on v (isClosed_eq ((F b (s.total.X.U k)).continuous.comp e.continuous)
    (e.continuous.comp (F (B.T b) k).continuous)) ?_
  exact fun n => hparts n hb

/-- Singular values of a bounded kernel transform by pullback on the base. -/
theorem OperatorLaws.sv_tr_proved {D : Kernels s} (A : OperatorLaws D) (j : ℕ)
    (k : s.total.X.H) (hk : BoundedField D.hs k) :
    D.singular j (s.total.X.U k) = B.U (D.singular j k) := by
  have hsv := A.singular.realise.choose_spec.2.1
  have hu : ∀ᵐ b ∂B.μ, B.U (D.singular j k) b = D.singular j k (B.T b) :=
    Lp.coeFn_compMeasurePreserving _ B.preserves
  apply Lp.ext
  filter_upwards [fibre_intertwine A k hk, hsv j (s.total.X.U k),
    B.preserves.quasiMeasurePreserving.ae (hsv j k), hu] with b he h₁ h₂ hU
  obtain ⟨e, he⟩ := he
  rw [hU, h₁, h₂]
  exact congrArg Complex.ofReal (approximationNumber_intertwine j e _ _ he)

/-- Continuity of each singular value extends transport to every L² kernel. -/
theorem OperatorLaws.sv_tr {D : Kernels s} (A : OperatorLaws D) (j : ℕ)
    (k : s.total.X.H) : D.singular j (s.total.X.U k) = B.U (D.singular j k) := by
  have hc := A.singular.bound.sv_cont j
  refine closure_minimal ?_ (isClosed_eq (hc.comp s.total.X.U.continuous)
    (B.U.continuous.comp hc)) (GeneralRows.dense_bounded D.hs D.hs_law k)
  exact fun l hl => A.sv_tr_proved j l hl

end RigidProducts
