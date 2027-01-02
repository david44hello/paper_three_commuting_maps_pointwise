-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.HSAnalytic
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.LinearOp
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace RigidProducts

open GeneralSpectral

variable {B : System} {X : Extension B}

namespace MatrixEntries

def bounded (C : Coordinate X) : Submodule ℂ C.K where
  carrier := {k | BoundedField C.D.hs k}
  zero_mem' := by
    refine ⟨0, ?_⟩
    filter_upwards [C.D.hs.part_smul 0 (0 : C.K)] with b hb
    simpa using congrArg norm hb |>.le
  add_mem' := by
    rintro k l ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd, C.D.hs.part_add k l] with b h₁ h₂ h
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  smul_mem' := by
    rintro z k ⟨c, hc⟩
    refine ⟨‖z‖ * c, ?_⟩
    filter_upwards [hc, C.D.hs.part_smul z k] with b hb h
    rw [h, norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg z)

/-- Pair a variable section with a fixed frame vector. Its norm is dominated by
the section size, so the coefficient belongs to the base L² space. -/
private theorem sectionCoeff (C : Coordinate X) (E : MeasurableFrame C.D.sec) (i : Slot) :
    ∃ L : X.X.H →ₗ[ℂ] B.H, ∀ v, ∀ᵐ b ∂B.μ,
      L v b = ⟪E.vec b i, C.D.sec.part b v⟫_ℂ := by
  obtain ⟨u, hu⟩ := E.measurable i
  let q (v : X.X.H) (b : B.Ω) := ⟪C.D.sec.part b u, C.D.sec.part b v⟫_ℂ
  have hq (v) : MemLp (q v) 2 B.μ := by
    refine (Lp.memLp (C.D.sec.size v)).of_le (inner_integral C u v).1.aestronglyMeasurable ?_
    filter_upwards [hu, E.norm_le_one i, C.D.sec.part_size v] with b he hn hv
    unfold q
    rw [he, ← hv]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  let c (v : X.X.H) := (hq v).toLp (q v)
  have hc (v) : ∀ᵐ b ∂B.μ, c v b = ⟪E.vec b i, C.D.sec.part b v⟫_ℂ := by
    filter_upwards [(hq v).coeFn_toLp, hu] with b hb he
    exact hb.trans (by unfold q; rw [he])
  refine ⟨{ toFun := c, map_add' := ?_, map_smul' := ?_ }, hc⟩
  · intro v w
    apply Lp.ext
    filter_upwards [hc (v + w), hc v, hc w, C.D.sec.part_add v w,
      Lp.coeFn_add (c v) (c w)] with b h h₁ h₂ ha he
    rw [h, ha, inner_add_right, he, Pi.add_apply, h₁, h₂]
  · intro z v
    change c (z • v) = z • c v
    apply Lp.ext
    filter_upwards [hc (z • v), hc v, C.D.sec.part_smul z v,
      Lp.coeFn_smul z (c v)] with b h h₁ hs he
    rw [h, hs, inner_smul_right, he, Pi.smul_apply, h₁, smul_eq_mul]

private theorem boundedCoeff (C : Coordinate X) (E F : MeasurableFrame C.D.sec)
    (i j : Slot) :
    ∃ L : bounded C →ₗ[ℂ] B.H, ∀ k : bounded C, ∀ᵐ b ∂B.μ,
      L k b = ⟪E.vec b i, field C k b (F.vec b j)⟫_ℂ := by
  obtain ⟨v, hv⟩ := F.measurable j
  obtain ⟨L, hL⟩ := sectionCoeff C E i
  let A : bounded C →ₗ[ℂ] X.X.H :=
    { toFun := fun k => C.D.op k v
      map_add' := by
        intro k l
        change C.D.op (k.val + l.val) v = _
        rw [C.ops.formula.add k l k.property l.property]
        rfl
      map_smul' := by
        intro z k
        change C.D.op (z • k.val) v = _
        rw [C.ops.formula.smul z k k.property]
        rfl }
  refine ⟨L.comp A, fun k => ?_⟩
  filter_upwards [hL (C.D.op k v), hv, C.ops.singular.realise.choose_spec.2.2 k k.property v]
    with b he hf ha
  exact he.trans (by rw [ha, hf])

private theorem normSquare (x : B.H) :
    Integrable (fun b => ‖x b‖ ^ 2) B.μ ∧ (∫ b, ‖x b‖ ^ 2 ∂B.μ) = ‖x‖ ^ 2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) x x
  have he := integral_re hi
  rw [← L2.inner_def, inner_self_eq_norm_sq] at he
  exact ⟨by simpa only [inner_self_eq_norm_sq] using hi.re,
    by simpa only [inner_self_eq_norm_sq] using he⟩

/-- Integrate pointwise Parseval with the nonnegative summands as their own
dominating series. -/
private theorem integrateSum (x : ℕ → B.H) (y : B.H)
    (h : ∀ᵐ b ∂B.μ, HasSum (fun j => ‖x j b‖ ^ 2) (‖y b‖ ^ 2)) :
    HasSum (fun j => ‖x j‖ ^ 2) (‖y‖ ^ 2) := by
  let q (j : ℕ) (b : B.Ω) := ‖x j b‖ ^ 2
  have ht : Integrable (fun b => ∑' j, q j b) B.μ :=
    (normSquare y).1.congr (h.mono fun _ hb => hb.tsum_eq.symm)
  have hs := hasSum_integral_of_dominated_convergence
    (F := q) (f := fun b => ‖y b‖ ^ 2) q
    (fun j => (normSquare (x j)).1.aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (h.mono fun _ hb => hb.summable) ht h
  simpa only [q, fun z : B.H => (normSquare z).2] using hs

private abbrev Target (B : System) := lp (fun _ : ℕ => B.H) 2

private theorem targetSum (x : Target B) :
    HasSum (fun j => ‖x j‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp) x

/-- Packing the coefficients into ℓ² lets a single isometric extension preserve
the full sum of squares, including at unbounded kernels. -/
private theorem extendIso (C : Coordinate X) (L : ℕ → bounded C →ₗ[ℂ] B.H)
    (hs : ∀ k : bounded C, HasSum (fun j => ‖L j k‖ ^ 2) (‖k.val‖ ^ 2)) :
    ∃ T : C.K →ₗᵢ[ℂ] Target B, ∀ (k : bounded C) j, T k.val j = L j k := by
  let A : bounded C →ₗ[ℂ] Target B :=
    { toFun := fun k => ⟨fun j => L j k, memℓp_gen (by simpa using (hs k).summable)⟩
      map_add' := fun k l => lp.ext (funext fun j => map_add (L j) k l)
      map_smul' := fun z k => lp.ext (funext fun j => map_smul (L j) z k) }
  have hd : DenseRange (bounded C).subtype :=
    (GeneralRows.dense_bounded C.D.hs C.D.hs_law).denseRange_subtypeVal
  have hn (k : bounded C) : ‖A k‖ = ‖(bounded C).subtype k‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((targetSum (A k)).unique (hs k))
  refine ⟨A.extendOfIsometry hd hn, fun k j => ?_⟩
  exact congrArg (fun t : Target B => t j) (A.extendOfIsometry_eq hd hn k)

/-- On a common subsequence the fibres converge in norm and the extended
coordinate converges pointwise. The singular model controls the operator
difference by the fibre difference. -/
private theorem extendCoeff (C : Coordinate X) (E F : MeasurableFrame C.D.sec)
    (i j : Slot) (L : C.K →L[ℂ] B.H)
    (hL : ∀ k : bounded C, ∀ᵐ b ∂B.μ,
      L k.val b = ⟪E.vec b i, field C k b (F.vec b j)⟫_ℂ)
    (k : C.K) : ∀ᵐ b ∂B.μ, L k b = ⟪E.vec b i, field C k b (F.vec b j)⟫_ℂ := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
    (GeneralRows.dense_bounded C.D.hs C.D.hs_law k)
  obtain ⟨n, hn, hf⟩ := GeneralRows.subseq_part C.D.hs ht
  have ht' : Tendsto (fun r => L (u (n r))) atTop (𝓝 (L k)) :=
    (L.continuous.tendsto k).comp (ht.comp hn.tendsto_atTop)
  obtain ⟨m, hm, hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  have hdist (r : ℕ) : ∀ᵐ b ∂B.μ, ‖field C (u r) b - field C k b‖ ≤
      ‖C.D.hs.part b (u r) - C.D.hs.part b k‖ := by
    filter_upwards [C.ops.singular.realise.choose_spec.1 (u r) k,
      C.D.hs.part_add (u r - k) k] with b he ha
    rw [sub_add_cancel] at ha
    rw [ha, add_sub_cancel_right]
    exact he
  filter_upwards [hf, hl, ae_all_iff.mpr hdist,
    ae_all_iff.mpr fun r => hL ⟨u r, hu r⟩] with b hb hlim hd he
  have hT : Tendsto (fun r => field C (u (n r)) b) atTop (𝓝 (field C k b)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun r => hd (n r))
      (tendsto_iff_norm_sub_tendsto_zero.mp hb)
  let eval : (Fibre C.D.sec b →L[ℂ] Fibre C.D.sec b) →L[ℂ] ℂ :=
    (innerSL ℂ (E.vec b i)).comp (ContinuousLinearMap.apply ℂ _ (F.vec b j))
  have heval := (eval.continuous.tendsto _).comp (hT.comp hm.tendsto_atTop)
  exact tendsto_nhds_unique hlim (heval.congr fun r => (he (n (m r))).symm)

end MatrixEntries

open MatrixEntries

/-- A fibrewise matrix identity for bounded kernels yields linear entries and
global Parseval on the entire kernel space. -/
theorem entries_of_matrix (C : Coordinate X)
    (h : ∀ (E F : GeneralSpectral.MeasurableFrame C.D.sec)
      (σ : ℕ ≃ GeneralSpectral.Slot × GeneralSpectral.Slot) (k : C.K),
      BoundedField C.D.hs k → ∀ᵐ b ∂B.μ, HasSum
        (fun j => ‖⟪E.vec b (σ j).1, GeneralSpectral.field C k b (F.vec b (σ j).2)⟫_ℂ‖ ^ 2)
        (‖C.D.hs.part b k‖ ^ 2)) :
    GeneralSpectral.HilbertSchmidtEntries C := by
  intro E F σ
  choose L hL using fun j => boundedCoeff C E F (σ j).1 (σ j).2
  have hs (k : bounded C) : HasSum (fun j => ‖L j k‖ ^ 2) (‖k.val‖ ^ 2) := by
    rw [← C.D.hs.norm_size k.val]
    apply integrateSum (fun j => L j k) (C.D.hs.size k.val)
    filter_upwards [h E F σ k k.property, C.D.hs.part_size k.val,
      ae_all_iff.mpr fun j => hL j k] with b hb hn he
    simpa only [he, hn] using hb
  obtain ⟨T, hT⟩ := extendIso C L hs
  let Φ (j : ℕ) := (lp.evalCLM ℂ (fun _ : ℕ => B.H) 2 j).comp T.toContinuousLinearMap
  refine ⟨LinearMap.pi (fun j => (Φ j).toLinearMap), ?_, ?_⟩
  · intro k
    have hsum := targetSum (T k)
    rw [T.norm_map] at hsum
    exact hsum
  · intro k j
    apply extendCoeff C E F (σ j).1 (σ j).2 (Φ j) _ k
    intro l
    change ∀ᵐ b ∂B.μ, T l.val j b = _
    rw [hT]
    exact hL j l

end RigidProducts
