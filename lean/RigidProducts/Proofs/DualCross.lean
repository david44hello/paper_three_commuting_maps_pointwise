-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Lift
public import RigidProducts.Proofs.ActBounds
public import RigidProducts.Proofs.ProveEntries

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

namespace RigidProducts
open GeneralSpectral MatrixEntries

variable {B : System} {X Y : Extension B} {p : Pair X Y} {C : Coordinate X}

section
variable {Z : Extension B} {V : View B Z.X} {S : Set B.Ω} {u v w : Z.X.H}

/-- Localize just the first variable of an inner product. -/
theorem GeneralSpectral.Restricts.inner_left (hν : V.ν = Z.law) (h : Restricts V S u w)
    (hS : MeasurableSet S) (v : Z.X.H) :
    (∫ b in S, ⟪V.part b u, V.part b v⟫_ℂ ∂B.μ) = ⟪w, v⟫_ℂ := by
  rw [← integral_indicator hS, (view_inner_integral V hν w v).2]
  apply integral_congr_ae
  filter_upwards [h] with b hb
  by_cases ho : b ∈ S
  · rw [Set.indicator_of_mem ho, hb.1 ho]
  · rw [Set.indicator_of_notMem ho, hb.2 ho, inner_zero_left]

theorem GeneralSpectral.Restricts.bounded (h : Restricts V S u w) (hu : BoundedField V u) :
    BoundedField V w := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨c, ?_⟩
  filter_upwards [h, hc] with b hb hd
  by_cases ho : b ∈ S
  · rwa [hb.1 ho]
  · rw [hb.2 ho, norm_zero]
    exact (norm_nonneg _).trans hd

end

namespace Lift

variable (L : Lift p C)

structure Linear (L : Lift p C) : Prop where
  add : ∀ k l, BoundedField C.D.hs k → BoundedField C.D.hs l → L.act (k + l) = L.act k + L.act l
  smul : ∀ k, BoundedField C.D.hs k → ∀ z : ℂ, L.act (z • k) = z • L.act k

theorem Linear.diff {L : Lift p C} (h : Linear L) {k l : C.K}
    (hk : BoundedField C.D.hs k) (hl : BoundedField C.D.hs l) :
    L.act (k - l) = L.act k - L.act l := by
  have hkl : BoundedField C.D.hs (k-l) := (bounded C).sub_mem hk hl
  apply eq_sub_iff_add_eq.mpr
  rw [← h.add _ _ hkl hl, sub_add_cancel]

/-- Extend the bounded-kernel action on a single bounded section by continuity. -/
theorem extendAction (H : Linear L) (g : p.total.X.H) (hg : BoundedField p.total.view g) :
    ∃ T : C.K →L[ℂ] p.total.X.H,
      ∀ k, BoundedField C.D.hs k → T k = L.act k g := by
  let T : bounded C →ₗ[ℂ] p.total.X.H :=
    { toFun := fun k => L.act k g
      map_add' := by
        intro k l
        change L.act (k.val + l.val) g = _
        rw [H.add k l k.property l.property]
        rfl
      map_smul' := by
        intro z k
        change L.act (z • k.val) g = _
        rw [H.smul k k.property z]
        rfl }
  have hd : DenseRange (bounded C).subtype :=
    (GeneralRows.dense_bounded C.D.hs C.D.hs_law).denseRange_subtypeVal
  obtain ⟨c, hc⟩ := hg
  have hn (k : bounded C) : ‖T k‖ ≤ c * ‖(bounded C).subtype k‖ := by
    rw [mul_comm]
    exact norm_le_of_fibre_mul p.total.view C.D.hs hc (L.bound k k.property g)
  refine ⟨T.extendOfNorm (bounded C).subtype, fun k hk => ?_⟩
  exact T.extendOfNorm_eq hd ⟨c, hn⟩ ⟨k, hk⟩

/-- The action pairing defines the cross kernel by Riesz duality. -/
def cross (f g : p.total.X.H) : C.K :=
  open Classical in
  if h : ∃ K : C.K, ∀ k, BoundedField C.D.hs k → ⟪k,K⟫_ℂ = ⟪L.act k g, f⟫_ℂ
  then h.choose else 0

theorem pairing (H : Linear L) (f g : p.total.X.H) (hg : BoundedField p.total.view g)
    (k : C.K) (hk : BoundedField C.D.hs k) : ⟪k,L.cross f g⟫_ℂ = ⟪L.act k g, f⟫_ℂ := by
  classical
  obtain ⟨T, ht⟩ := L.extendAction H g hg
  have h : ∃ K : C.K, ∀ k, BoundedField C.D.hs k → ⟪k,K⟫_ℂ = ⟪L.act k g, f⟫_ℂ := by
    refine ⟨T.adjoint f, fun k hb => ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right, ht k hb]
  rw [cross, dite_eq_left h]
  exact h.choose_spec k hk

/-- Restricting a kernel to a measurable base set restricts its action. -/
theorem restrict_action (H : Linear L) (g : p.total.X.H) {S : Set B.Ω}
    {k l : C.K} (hk : BoundedField C.D.hs k) (hl : Restricts C.D.hs S k l) :
    Restricts p.total.view S (L.act k g) (L.act l g) := by
  have hbl := hl.bounded hk
  have hdiff : BoundedField C.D.hs (l - k) := (bounded C).sub_mem hbl hk
  have h := L.bound _ hdiff g
  rw [H.diff hbl hk] at h
  filter_upwards [h, L.bound _ hbl g, hl, C.D.hs.part_add (l-k) k,
    p.total.view.part_add (L.act l g - L.act k g) (L.act k g)]
    with b hd h₁ hb ha hc
  rw [sub_add_cancel] at ha hc
  constructor
  · intro hs
    rw [← sub_eq_zero, ← eq_sub_iff_add_eq.mpr hc.symm]
    apply norm_le_zero_iff.mp
    rw [eq_sub_iff_add_eq.mpr ha.symm, hb.1 hs, sub_self, norm_zero, zero_mul] at hd
    exact hd
  · intro hs
    rw [hb.2 hs, norm_zero, zero_mul] at h₁
    exact norm_le_zero_iff.mp h₁

theorem pairing_fibre (H : Linear L) (f g : p.total.X.H) (hg : BoundedField p.total.view g)
    (k : C.K) (hk : BoundedField C.D.hs k) :
    ∀ᵐ b ∂B.μ,
      ⟪C.D.hs.part b k, C.D.hs.part b (L.cross f g)⟫_ℂ =
      ⟪p.total.view.part b (L.act k g), p.total.view.part b f⟫_ℂ := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (view_inner_integral _ C.D.hs_law k (L.cross f g)).1.integrableOn)
    (fun _ _ _ => (view_inner_integral p.total.view (X := p.total) rfl (L.act k g) f).1.integrableOn)
  intro S hS _
  obtain ⟨l, hl⟩ := exists_view_restriction C.D.hs C.D.hs_law hS k
  rw [hl.inner_left C.D.hs_law hS, (L.restrict_action H g hk hl).inner_left
    (Z := p.total) rfl hS]
  exact L.pairing H f g hg l (hl.bounded hk)

/-- Test the cross kernel against a sequence of bounded kernels approaching it.
A single subsequence gives the required pointwise estimate. -/
theorem bound_cross (H : Linear L) (f g : p.total.X.H) (hg : BoundedField p.total.view g) :
    ∀ᵐ b ∂B.μ, ‖C.D.hs.part b (L.cross f g)‖ ≤
      ‖p.total.view.part b f‖ * ‖p.total.view.part b g‖ := by
  let K := L.cross f g
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
    (GeneralRows.dense_bounded C.D.hs C.D.hs_law K)
  obtain ⟨n, -, hn⟩ := GeneralRows.subseq_part C.D.hs ht
  filter_upwards [hn, ae_all_iff.mpr (fun i => L.pairing_fibre H f g hg (u i) (hu i)),
    ae_all_iff.mpr (fun i => L.bound (u i) (hu i) g)] with b hpart he hb
  let v := C.D.hs.part b K
  let c := ‖p.total.view.part b f‖ * ‖p.total.view.part b g‖
  have hi : ‖⟪v,v⟫_ℂ‖ ≤ ‖v‖ * c := by
    refine le_of_tendsto_of_tendsto (hpart.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))).norm
      (hpart.norm.mul_const c) (Eventually.of_forall fun i => ?_)
    change ‖⟪C.D.hs.part b (u (n i)), C.D.hs.part b (L.cross f g)⟫_ℂ‖ ≤ _
    rw [he]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (hb (n i)) (norm_nonneg _)).trans_eq ?_
    unfold c
    ring
  change ‖v‖ ≤ c
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg v), sq] at hi
  by_cases hz : v = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact le_of_mul_le_mul_left hi (norm_pos_iff.mpr hz)

end Lift
end RigidProducts
