-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.FiniteRank

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Bessel bounds the size of every orthonormal family in the fibre.
Parseval on a finite orthonormal basis then identifies its rank. -/
theorem ProjectionFrame.rankTrace {D : Kernels s} (h : ProjectionFrame D) : RankTrace D := by
  intro P hP ha hi
  obtain ⟨S, hmem, hframe⟩ := h P hP ha hi
  refine ⟨S, hmem, ?_⟩
  filter_upwards [hframe] with b hb
  have hsum (m : ℕ) (v : Fin m → ↥(S b)) (hv : Orthonormal ℂ v) :
      (∑ i, ‖v i‖ ^ 2) = (m : ℝ) := by
    simp only [hv.1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hfin : FiniteDimensional ℂ (S b) := by
    refine (dimension_from_frames (S b) ⌊‖D.hs.part b P‖ ^ 2⌋₊ ?_).1
    intro m v hv ho
    let w : Fin m → ↥(S b) := fun i => ⟨v i, hv i⟩
    have hw : Orthonormal ℂ w := ⟨ho.1, ho.2⟩
    exact Nat.le_floor ((hsum m w hw).symm.trans_le (hb m w hw).1)
  let e := stdOrthonormalBasis ℂ (S b)
  refine ⟨hfin, ?_⟩
  exact (hsum _ e e.orthonormal).symm.trans ((hb _ e e.orthonormal).2 e.toBasis.span_eq)

end RigidProducts
