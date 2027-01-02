-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.ProductDensity
public import RigidProducts.Proofs.ProductRank

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts
namespace ElementaryAction

variable {B : System}

private theorem bounded_step {Y : System} {W : View B Y} {f : Y.H}
    (hf : BoundedField W f) : BoundedField W (Y.U f) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, by simpa only [pow_one] using W.tr_uniform f c 1 hc⟩

/-- Conjugation carries the range to its pullback, preserving the fibre rank bound. -/
private theorem proj_step {Y : Extension B} {s : Pair Y Y} {D : Kernels s}
    (A : OperatorLaws D) {P : s.total.X.H} {d : ℕ} (hp : D.Proj P d) :
    D.Proj (s.total.X.U P) d := by
  refine ⟨bounded_step hp.1, by rw [A.adj_tr, hp.2.1], ?_, ?_⟩
  · simpa only [pow_one, hp.2.2.1] using (A.covariance.tr_mul A P P 1 hp.1 hp.1).symm
  · have hr := D.translate Y.law_preserving _ d 1 hp.2.2.2
    rw [← A.covariance.tr_range P 1 hp.1, pow_one] at hr
    exact hr

variable {ι : Type} [Fintype ι] {X : ι → Extension B} {p : Product X}

/-- Forward direction of the private `tensor_prod_U_iff` in TensorStable. -/
private theorem tensor_prod_U (v : p.total.X.H) (f : ∀ j, (X j).X.H)
    (hv : ∀ᵐ x ∂p.total.X.μ, v x = ∏ j, f j ((p.coord j).π x)) :
    ∀ᵐ x ∂p.total.X.μ, p.total.X.U v x = ∏ j, (X j).X.U (f j) ((p.coord j).π x) := by
  have hcoord (j : ι) : (X j).X.U (f j) ∘ (p.coord j).π =ᵐ[p.total.X.μ]
      f j ∘ (p.coord j).π ∘ p.total.X.T :=
    ((p.coord j).law.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving (f j) (X j).X.preserves)).trans
        ((p.coord j).intertwines.symm.fun_comp (f j))
  have hU : ∀ᵐ x ∂p.total.X.μ, p.total.X.U v x = v (p.total.X.T x) :=
    Lp.coeFn_compMeasurePreserving v p.total.X.preserves
  filter_upwards [hU, p.total.X.preserves.quasiMeasurePreserving.ae hv, ae_all_iff.mpr hcoord]
    with x hx ht hc
  exact hx.trans (ht.trans (Finset.prod_congr rfl fun j _ => (hc j).symm))

variable {C : ∀ i, Coordinate (X i)} {V : View B p.total.X} {axis : ∀ i, Axis (C i) V}

/-- On a bounded elementary tensor, only the updated factor needs conjugation.
The two continuous linear maps then agree on the entire product space. -/
private theorem act_step (h : ElementaryAction p C V axis) (i : ι) (P : (C i).K)
    (d : ℕ) (hp : (C i).D.Proj P d) (v : p.total.X.H) :
    p.total.X.U ((axis i).act P v) =
      (axis i).act ((C i).square.total.X.U P) (p.total.X.U v) := by
  classical
  let U : p.total.X.H →L[ℂ] p.total.X.H := p.total.X.U
  let L := U.comp ((axis i).act P)
  let R := ((axis i).act ((C i).square.total.X.U P)).comp U
  have hd := p.dense_bounded_tensors (fun j => (C j).D.sec) (fun j => (C j).D.sec_law)
  refine closure_minimal ?_ (isClosed_eq L.continuous R.continuous) (hd v)
  change Submodule.span ℂ _ ≤ L.toLinearMap.eqLocus R.toLinearMap
  refine Submodule.span_le.mpr ?_
  rintro w ⟨f, hf, hw⟩
  change L w = R w
  let g (j : ι) := (X j).X.U (f j)
  have hL := tensor_prod_U (p := p) _ _ (h.on_pure i P d hp f hf w hw)
  have hR := h.on_pure i _ d (proj_step (C i).ops hp) g (fun j => bounded_step (hf j))
    (p.total.X.U w) (tensor_prod_U (p := p) w f hw)
  have he : Function.update g i ((C i).D.op ((C i).square.total.X.U P) (g i)) =
      fun j => (X j).X.U (Function.update f i ((C i).D.op P (f i)) j) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      exact (C i).ops.covariance.conj P hp.1 (f i)
    · simp only [Function.update_of_ne hji, g]
  rw [he] at hR
  apply Lp.ext
  filter_upwards [hL, hR] with x hx hy
  exact hx.trans hy.symm

/-- Transporting a projection action through any forward iterate transports
both the projection kernel and the vector on which it acts. -/
theorem act_tr (h : ElementaryAction p C V axis) (i : ι) (P : (C i).K)
    (d : ℕ) (hp : (C i).D.Proj P d) (v : p.total.X.H) (m : ℕ) :
    (p.total.X.U ^ m) ((axis i).act P v) =
      (axis i).act (((C i).square.total.X.U ^ m) P) ((p.total.X.U ^ m) v) := by
  induction m generalizing P v with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ p.total.X.U, pow_succ (C i).square.total.X.U]
    exact (congrArg (p.total.X.U ^ m) (h.act_step i P d hp v)).trans
      (ih _ (proj_step (C i).ops hp) (p.total.X.U v))

end ElementaryAction
end RigidProducts
