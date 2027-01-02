-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Pull

@[expose] public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace RigidProducts

namespace Factor

variable {X B : System} (q : Factor X B)

/-- Expectation onto a factor, with values in the factor's own Hilbert space. -/
def expect : X.H →L[ℂ] B.H := q.pull.toContinuousLinearMap.adjoint

theorem expect_inner (f : X.H) (g : B.H) :
    ⟪q.expect f, g⟫_ℂ = ⟪f, q.pull g⟫_ℂ :=
  q.pull.toContinuousLinearMap.adjoint_inner_left g f

theorem expect_U (f : X.H) : q.expect (X.U f) = B.U (q.expect f) := by
  apply ext_inner_right ℂ
  intro g
  obtain ⟨h, rfl⟩ := B.U.surjective g
  rw [B.U.inner_map_map, q.expect_inner, q.expect_inner, q.pull_U, X.U.inner_map_map]

theorem expect_pull (g : B.H) : q.expect (q.pull g) = g := by
  apply ext_inner_right ℂ
  intro h
  rw [q.expect_inner, q.pull.inner_map_map]

/-- Pulling the expectation back gives a nearest point in the pullback range. -/
theorem dist_pull_expect_le (f : X.H) (g : B.H) :
    dist f (q.pull (q.expect f)) ≤ dist f (q.pull g) := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (q.pull.toContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero
    f (q.expect f)).mpr ?_ g
  change q.expect (f - q.pull (q.expect f)) = 0
  rw [map_sub, q.expect_pull, sub_self]

end Factor

variable {B : System} {ι : Type} {X : ι → Extension B}

namespace WindowChain

variable {p : Product X} (c : WindowChain p)

/-- An approximant in one window remains available in every later window. -/
theorem tendsto_pull_expect (f : p.total.X.H) :
    Tendsto (fun k => (c.stage k).project.pull ((c.stage k).project.expect f)) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (c.dense f) ε hε
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  filter_upwards [eventually_ge_atTop j] with k hk
  obtain ⟨g, rfl⟩ := c.nested hk hj
  rw [dist_comm]
  exact ((c.stage k).project.dist_pull_expect_le f g).trans_lt hdist

/-- The adjoints of the window pullbacks supply all the expectation data. -/
def toExhaustion : Exhaustion p where
  stage := c.stage
  expect k := (c.stage k).project.expect
  intertwine k := (c.stage k).project.expect_U
  dense := c.tendsto_pull_expect

end WindowChain

end RigidProducts
