-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.Flattening
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.SectionViews
public import RigidProducts.Proofs.Transport
public import RigidProducts.Proofs.SingularTransport

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts
namespace GeneralSpectral

variable {B Y : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
    {cut : ℝ → C.K → C.K}

theorem eq_of_parts (W : View B Y) {u v : Y.H}
    (h : ∀ᵐ b ∂B.μ, W.part b u = W.part b v) : u = v := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← W.norm_size, norm_eq_zero]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 B.μ).symm
  filter_upwards [h, W.part_add (u - v) v, W.part_size (u - v)] with b he ha hn
  rw [sub_add_cancel] at ha
  change W.size (u - v) b = 0
  rw [← norm_eq_zero, ← hn, eq_sub_iff_add_eq.mpr ha.symm, he, sub_self, norm_zero]

/-- A fixed scalar gives the same eigenvector equation globally and fibrewise.
This formulation includes zero sections and zero frame slots. -/
theorem op_eq_smul_iff {k : C.K} (hk : BoundedField C.D.hs k) (u : X.X.H) (z : ℂ) :
    C.D.op k u = z • u ↔
      ∀ᵐ b ∂B.μ, field C k b (C.D.sec.part b u) = z • C.D.sec.part b u := by
  have act := C.ops.singular.realise.choose_spec.2.2 k hk u
  have sm := C.D.sec.part_smul z u
  constructor
  · intro he
    rw [he] at act
    filter_upwards [act, sm] with b ha hs
    exact ha.symm.trans hs
  · intro he
    apply eq_of_parts C.D.sec
    filter_upwards [act, sm, he] with b ha hs hb
    exact (ha.trans hb).trans hs.symm

/-- The fibre cut rule descends to every global eigenvector with real eigenvalue. -/
theorem CutAction.op_eq_smul (hc : CutAction C cut) (hb : BoundedCuts C cut)
    {k : C.K} (hk : PositiveField C k) (hom : C.Homogeneous k) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} {u : X.X.H} (hu : C.D.op k u = (t : ℂ) • u) :
    C.D.op (cut δ k) u = (mark δ t : ℂ) • u := by
  apply (op_eq_smul_iff (hb k hk hom δ hδ).1 u _).mpr
  filter_upwards [hc k hk hom δ hδ, (op_eq_smul_iff hk.1 u _).mp hu] with b hcut he
  exact hcut t _ he

/-- For a positive homogeneous field, its global eigenvectors determine the
action of any bounded kernel. Only the countably many frame sections need a
common conull set. Their values span a dense subspace in each such fibre. -/
theorem SingleFieldSpectralTheorem.eq_of_op_eq_on_eigenvectors
    (hs : SingleFieldSpectralTheorem C.D.sec) {k P Q : C.K}
    (hk : PositiveField C k) (hom : C.Homogeneous k)
    (hP : BoundedField C.D.hs P) (hQ : BoundedField C.D.hs Q)
    (h : ∀ (t : ℝ) (u : X.X.H), C.D.op k u = (t : ℂ) • u →
      C.D.op P u = C.D.op Q u) : P = Q := by
  obtain ⟨E, hd, -⟩ := hs.diagonalize hk hom
  have actP := C.ops.singular.realise.choose_spec.2.2 P hP
  have actQ := C.ops.singular.realise.choose_spec.2.2 Q hQ
  have onFrame (i : Slot) : ∀ᵐ b ∂B.μ,
      field C P b (E.vec b i) = field C Q b (E.vec b i) := by
    obtain ⟨u, hu⟩ := E.measurable i
    have he : C.D.op k u = (padded (C.spectrum k) i : ℂ) • u := by
      apply (op_eq_smul_iff hk.1 u _).mpr
      filter_upwards [hu, hd] with b hb heig
      rw [hb]
      exact heig i
    have hp := actP u
    rw [h _ u he] at hp
    filter_upwards [hu, hp, actQ u] with b hb hp' hq
    rw [← hb]
    exact hp'.symm.trans hq
  have fields : ∀ᵐ b ∂B.μ, field C P b = field C Q b := by
    filter_upwards [E.total, ae_all_iff.mpr onFrame] with b ht he
    apply ContinuousLinearMap.ext_on ht
    rintro _ ⟨i, rfl⟩
    exact he i
  apply C.ops.faith P Q hP hQ
  apply ContinuousLinearMap.ext
  intro u
  apply eq_of_parts C.D.sec
  filter_upwards [fields, actP u, actQ u] with b he hp hq
  exact (hp.trans (DFunLike.congr_fun he _)).trans hq.symm

private theorem bounded_iterate {W : View B Y} {u : Y.H} (hu : BoundedField W u) (m : ℕ) :
    BoundedField W ((Y.U ^ m) u) := by
  obtain ⟨c, hc⟩ := hu
  exact ⟨c, W.tr_uniform u c m hc⟩

private theorem op_iterate {k : C.K} (hk : BoundedField C.D.hs k) (m : ℕ) (u : X.X.H) :
    C.D.op ((C.square.total.X.U ^ m) k) ((X.X.U ^ m) u) = (X.X.U ^ m) (C.D.op k u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ' C.square.total.X.U, pow_succ' X.X.U]
    exact (C.ops.covariance.conj _ (bounded_iterate hk m) ((X.X.U ^ m) u)).trans
      (congrArg X.X.U ih)

private theorem homogeneous_iterate {k : C.K} (hom : C.Homogeneous k) (m : ℕ) :
    C.Homogeneous ((C.square.total.X.U ^ m) k) := by
  induction m with
  | zero => exact hom
  | succ m ih =>
    intro j
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, C.ops.sv_tr]
    obtain ⟨z, hz⟩ := ih j
    rw [← hz]
    exact ⟨z, rfl⟩

/-- Pull an eigenvector of the transported field back along the section
unitary. Both candidate cuts then act by the same scalar on that vector. -/
theorem CutAction.cut_tr (hc : CutAction C cut) (hb : BoundedCuts C cut)
    (hs : SingleFieldSpectralTheorem C.D.sec) {k : C.K}
    (hk : PositiveField C k) (hom : C.Homogeneous k) (m : ℕ)
    (hm : PositiveField C ((C.square.total.X.U ^ m) k)) {δ : ℝ} (hδ : 0 < δ) :
    cut δ ((C.square.total.X.U ^ m) k) = (C.square.total.X.U ^ m) (cut δ k) := by
  have hp := (hb k hk hom δ hδ).1
  apply hs.eq_of_op_eq_on_eigenvectors hm (homogeneous_iterate hom m)
    (hb _ hm (homogeneous_iterate hom m) δ hδ).1 (bounded_iterate hp m)
  intro t w hw
  obtain ⟨u, rfl⟩ := (X.X.U ^ m).surjective w
  have hu : C.D.op k u = (t : ℂ) • u := by
    apply (X.X.U ^ m).injective
    rw [← op_iterate hk.1 m u, hw, map_smul]
  rw [hc.op_eq_smul hb hm (homogeneous_iterate hom m) hδ hw, op_iterate hp m u, hc.op_eq_smul hb hk hom hδ hu, map_smul]

/-- Transport of homogeneous Gram cuts at every positive threshold. -/
theorem cut_tr_of_gramFields {a : Axis C V} (hgram : GramFields a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hb : BoundedCuts C a.cut) (F : Flattening a) :
    ∀ f δ (m : ℕ), BoundedField V f → C.Homogeneous (a.gram f) → 0 < δ →
      a.cut δ ((C.square.total.X.U ^ m) (a.gram f)) =
        (C.square.total.X.U ^ m) (a.cut δ (a.gram f)) := by
  intro f δ m hf hom hδ
  refine hcut.cut_tr hb hs (hgram f hf) hom m ?_ hδ
  have htr : a.gram ((Z.X.U ^ m) f) = (C.square.total.X.U ^ m) (a.gram f) :=
    F.cross_tr f f m hf hf
  rw [← htr]
  exact hgram _ (bounded_iterate hf m)

end GeneralSpectral
end RigidProducts
