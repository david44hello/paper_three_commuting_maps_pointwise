-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.SquareRows
public import RigidProducts.Proofs.BuildLift
public import RigidProducts.Proofs.ActBounds
public import RigidProducts.Proofs.SquareOp
public import RigidProducts.Proofs.BaseSingular
public import RigidProducts.Proofs.SquareAdjoint
public import RigidProducts.Proofs.SquareProduct
public import RigidProducts.Proofs.MeasureNumbers
public import RigidProducts.Proofs.PairExists

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace RigidProducts
namespace Square
variable {B : System} {X : Extension B} (s : Pair X X)

abbrev K := s.total.X.H
abbrev Mult := K s → K s →L[ℂ] K s

/-- The conjugate of the pullback under the coordinate swap. -/
def J : K s →ₛₗᵢ[starRingEnd ℂ] K s := GeneralRows.pull s.flip_preserves

def right (A : Mult s) (k : K s) : K s →L[ℂ] K s :=
  (J s).toContinuousLinearMap.comp ((A (J s k)).comp (J s).toContinuousLinearMap)

/-- The row representation and the adjoint do not depend on the multiplication
maps or the singular-value coordinates. -/
def data (A : Mult s) (d : ℕ → K s → B.H) : Kernels s where
  sec := X.view
  sec_law := rfl
  hs := s.total.view
  hs_law := rfl
  rows := s.rowExt.view
  row_prob := s.rowExt.prob
  row_meas := s.rowExt.measurable_law
  row_law := s.rowExt.disintegration
  op := Flattening.operator s.left s.right
  right := right s A
  left := A
  adj := J s
  singular := d

theorem formula (A : Mult s) (d : ℕ → K s → B.H) : KernelFormula (data s A d) :=
  SquareOp.formula _ rfl s.rowLaw_right_map

theorem transpose (A : Mult s) (d : ℕ → K s → B.H) : AdjointFormula (data s A d) :=
  GeneralRows.pull_ae s.flip_preserves

def seed : SquareData X := ⟨s, data s 0 0, formula s 0 0⟩

theorem singularData :
    ∃ d : ℕ → K s → B.H, ∀ A : Mult s, SingularModel (data s A d) := by
  obtain ⟨F, hF, hz, ha⟩ := s.fibre_operators (BuildLift.op_rep (seed s))
  have hr (k) (hk : BoundedField s.total.view k) : WeakField.Acts X (fun b => F b k) :=
    fun u => (WeakField.part X _).congr (ha k hk u)
  obtain ⟨d, hd⟩ := WeakField.singular_sections (s := s) F hF hz hr
  exact ⟨d, fun _ => ⟨F, hF, hd, ha⟩⟩

/-- The norm on the right is controlled by the same uniform bound as on the left. -/
theorem right_bound (A : Mult s) (k : K s) (c : ℝ) (hc : 0 ≤ c)
    (h : ‖A (J s k)‖ ≤ c) : ‖right s A k‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  change ‖J s (A (J s k) (J s f))‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact ((A (J s k)).le_of_opNorm_le h _).trans_eq (by rw [LinearIsometry.norm_map])

/-- The conditional integral constructs the square action. Its adjoint acts on
elementary tensors, so testing a product against simple functions proves multiplication. -/
theorem exists_data : ∃ D : Kernels s, OperatorLaws D ∧ D.sec = X.view ∧ D.op = Flattening.operator s.left s.right := by
  obtain ⟨d, hd⟩ := singularData s
  obtain ⟨A, hb, hA⟩ := BuildLift.exists_action s (seed s)
  let D := data s A d
  change Mult s at A
  change ∀ k, BoundedField D.hs k → ∀ v,
    ∀ᵐ b ∂B.μ, ‖D.hs.part b (A k v)‖ ≤ ‖D.hs.part b k‖ * ‖D.hs.part b v‖ at hb
  have M : SingularModel D := hd A
  have hop : D.op = Flattening.operator s.left s.right := rfl
  have tr : AdjointFormula D := transpose s A d
  have hleft (k : K s) (c : ℝ) (hc : Uniform D.hs k c) : ‖A k‖ ≤ c := by
    obtain ⟨b, hb'⟩ := Filter.Eventually.exists hc
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb')
    intro v
    rw [mul_comm]
    apply norm_le_of_fibre_mul D.hs D.hs hc
    filter_upwards [hb k ⟨c,hc⟩ v] with x hx
    rwa [mul_comm]
  have hbounded (k l : K s) (hk : BoundedField D.hs k) (hl : BoundedField D.hs l) :
      BoundedField D.hs (A k l) := by
    obtain ⟨c, hc⟩ := hk
    obtain ⟨r, hr⟩ := hl
    refine ⟨c*r, ?_⟩
    filter_upwards [hb k ⟨c,hc⟩ l, hc, hr] with b h h₁ h₂
    exact h.trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
  have hmul (k l : K s) (hk : BoundedField D.hs k) (hl : BoundedField D.hs l) :
      D.op (A k l) = D.op k * D.op l :=
    squareLeft_mul (D := D) hop A
      (fun P hP => square_act_adj M (A P) P hP (fun f _ => hA P hP f))
      k l hk hl (hbounded k l hk hl)
  have hadj := SquareOp.adj_op D hop tr
  have hswap : BoundedAdjoints D := BoundedAdjoints.of_conj_swap tr
  have hprod (k l : K s) (hk : BoundedField D.hs k) (hl : BoundedField D.hs l) :
      BoundedField D.hs (D.right l k) :=
    hswap _ (hbounded _ _ (hswap l hl) (hswap k hk))
  refine ⟨D, ⟨SquareOp.faith D hop, formula s A d, ?_, ?_, hprod, tr, M, hadj⟩, rfl, rfl⟩
  · intro k c hc
    obtain ⟨_, hkc⟩ := Filter.Eventually.exists hc
    exact ⟨SquareOp.op_norm_le D hop k c hc, hleft k c hc,
      right_bound s A k c ((norm_nonneg _).trans hkc)
        (hleft _ c (Uniform.conj_swap tr k c hc))⟩
  · intro k l hk hl
    have h : D.op (D.right l k) = D.op k * D.op l := by
      change D.op (D.adj (A (D.adj l) (D.adj k))) = _
      have h₁ := hswap l hl
      have h₂ := hswap k hk
      rw [hadj _ (hbounded _ _ h₁ h₂), hmul _ _ h₁ h₂, hadj l hl, hadj k hk]
      change ((D.op l).adjoint.comp (D.op k).adjoint).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.adjoint_adjoint]
      rfl
    exact ⟨SquareOp.faith D hop _ _ (hbounded k l hk hl) (hprod k l hk hl)
      ((hmul k l hk hl).trans h.symm), h⟩

end Square
end RigidProducts
