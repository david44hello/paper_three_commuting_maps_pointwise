-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Transport
public import RigidProducts.Proofs.Swap
public import RigidProducts.Proofs.KernelTransport

@[expose] public section

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

theorem OperatorLaws.covariance {D : Kernels s} (A : OperatorLaws D) : Covariance D :=
  ⟨A.formula.conj D.row_prob D.row_meas, A.prod_bound⟩

theorem OperatorLaws.adj_cont {D : Kernels s} (A : OperatorLaws D) :
    Continuous D.adj := A.transpose.isometry.continuous

theorem OperatorLaws.adj_tr {D : Kernels s} (A : OperatorLaws D) :
    ∀ k, D.adj (s.total.X.U k) = s.total.X.U (D.adj k) := A.transpose.transport

namespace Covariance

variable {D : Kernels s}

private theorem bounded_pow (D : Kernels s) (k : s.total.X.H) (m : ℕ)
    (hk : BoundedField D.hs k) : BoundedField D.hs ((s.total.X.U ^ m) k) := by
  obtain ⟨c, hc⟩ := hk
  exact ⟨c, D.hs.tr_uniform k c m hc⟩

private theorem conj_pow (H : Covariance D) (k : s.total.X.H)
    (m : ℕ) (hk : BoundedField D.hs k) (v : X.X.H) :
    D.op ((s.total.X.U ^ m) k) ((X.X.U ^ m) v) = (X.X.U ^ m) (D.op k v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ' s.total.X.U, pow_succ' X.X.U]
    exact (H.conj _ (bounded_pow D k m hk) ((X.X.U ^ m) v)).trans (congrArg X.X.U ih)

theorem tr_mul (H : Covariance D) (A : OperatorLaws D) :
    ∀ k l (m : ℕ), BoundedField D.hs k → BoundedField D.hs l →
      (s.total.X.U ^ m) (D.right l k) =
        D.right ((s.total.X.U ^ m) l) ((s.total.X.U ^ m) k) := by
  intro k l m hk hl
  have hkl := H.prod_bound k l hk hl
  have hk' := bounded_pow D k m hk
  have hl' := bounded_pow D l m hl
  apply A.faith _ _ (bounded_pow D _ m hkl) (H.prod_bound _ _ hk' hl')
  rw [(A.mul _ _ hk' hl').2]
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (X.X.U ^ m).surjective w
  rw [H.conj_pow _ m hkl v, (A.mul k l hk hl).2]
  change (X.X.U ^ m) (D.op k (D.op l v)) =
    D.op ((s.total.X.U ^ m) k) (D.op ((s.total.X.U ^ m) l) ((X.X.U ^ m) v))
  rw [H.conj_pow l m hl, H.conj_pow k m hk]

theorem tr_range (H : Covariance D) :
    ∀ k (m : ℕ), BoundedField D.hs k →
      Image (D.op ((s.total.X.U ^ m) k)) =
        (Image (D.op k)).map (X.X.U ^ m).toLinearEquiv.toLinearMap := by
  intro k m hk
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (X.X.U ^ m).surjective w
    exact ⟨D.op k v, ⟨v, rfl⟩, (H.conj_pow k m hk v).symm⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨(X.X.U ^ m) v, H.conj_pow k m hk v⟩

end Covariance

end RigidProducts
