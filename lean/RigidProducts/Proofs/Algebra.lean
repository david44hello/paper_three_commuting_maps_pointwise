-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Block
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.SingularTransport

@[expose] public section

open Filter

namespace RigidProducts

private theorem rigid_of_intertwines {Y Z : System} {n : Times} {f : Y.H → Z.H}
    (hc : Continuous f) (hU : ∀ x, f (Y.U x) = Z.U (f x)) {k : Y.H}
    (hk : Rigid Y n k) : Rigid Z n (f k) := by
  have hpow (m : ℕ) : f ((Y.U ^ m) k) = (Z.U ^ m) (f k) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ' Y.U, pow_succ' Z.U]
      change f (Y.U ((Y.U ^ m) k)) = Z.U ((Z.U ^ m) (f k))
      rw [hU, ih]
  unfold Rigid at hk ⊢
  exact ((hc.tendsto k).comp hk).congr' (Eventually.of_forall fun i => hpow (n i))

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}
    (A : OperatorLaws D) {n : Times}

include A

theorem OperatorLaws.rigid_mul
    (hnorm : ∀ k, Rigid s.total.X n k → Uniform D.hs k ‖k‖)
    {k l : s.total.X.H} (hk : Rigid s.total.X n k) (hl : Rigid s.total.X n l) :
    Rigid s.total.X n (D.right l k) := by
  have uk := hnorm k hk
  have ul := hnorm l hl
  have bk : BoundedField D.hs k := ⟨_, uk⟩
  have bl : BoundedField D.hs l := ⟨_, ul⟩
  rw [Rigid, tendsto_iff_dist_tendsto_zero] at hk hl ⊢
  simp only [dist_eq_norm] at hk hl ⊢
  have hlim := (hl.const_mul ‖k‖).add (hk.const_mul ‖l‖)
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) ?_
  intro i
  let k' := (s.total.X.U ^ n i) k
  let l' := (s.total.X.U ^ n i) l
  have uk' : Uniform D.hs k' ‖k‖ := D.hs.tr_uniform k _ (n i) uk
  have bk' : BoundedField D.hs k' := ⟨_, uk'⟩
  have bl' : BoundedField D.hs l' := ⟨_, D.hs.tr_uniform l _ (n i) ul⟩
  have hdiff : (s.total.X.U ^ n i) (D.right l k) - D.right l k =
      D.left k' (l' - l) + D.right l (k' - k) := by
    rw [A.covariance.tr_mul A k l _ bk bl, map_sub, map_sub, (A.mul k' l' bk' bl').1,
      (A.mul k' l bk' bl).1, sub_add_sub_cancel]
  dsimp only
  rw [hdiff]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (((D.left k').le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (A.estimate k' _ uk').2.1 (norm_nonneg _)))
    (((D.right l).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (A.estimate l _ ul).2.2 (norm_nonneg _)))

theorem OperatorLaws.rigid_adj {k : s.total.X.H} (hk : Rigid s.total.X n k) :
    Rigid s.total.X n (D.adj k) :=
  rigid_of_intertwines A.adj_cont A.adj_tr hk

theorem OperatorLaws.singular_const (ht : TrivialAt B n) {k : s.total.X.H}
    (hk : Rigid s.total.X n k) (j : ℕ) : D.singular j k ∈ B.consts :=
  ht _ (rigid_of_intertwines (A.singular.bound.sv_cont j) (A.sv_tr j) hk)

end RigidProducts
