-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Pull
public import RigidProducts.Proofs.Truncation

@[expose] public section

/-!
# Mild mixing and rigid factors

A returning observable generates a factor on the two-sided path space. The
same sequence works for the whole factor, first for bounded continuous
observables by almost everywhere subsequence convergence, then by L² density.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace RigidProducts

namespace OrbitFactor

abbrev Path := ℤ → ℂ

def shift : Path ≃ᵐ Path :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℂ) (Equiv.addRight 1)).symm

theorem shift_apply (y : Path) (k : ℤ) : shift y k = y (k + 1) := rfl

variable {X : System} (f : X.H)

/-- The orbit of the measurable representative of an L² observable. -/
def path (x : X.Ω) (k : ℤ) : ℂ :=
  f (((X.T.toEquiv : Equiv.Perm X.Ω) ^ k) x)

private theorem preserves_zpow (X : System) (k : ℤ) :
    MeasurePreserving ((X.T.toEquiv : Equiv.Perm X.Ω) ^ k) X.μ X.μ := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact X.preserves.iterate m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact (X.preserves.symm X.T).iterate (m + 1)

theorem measurable_path : Measurable (path f) :=
  measurable_pi_iff.mpr fun k =>
    (Lp.stronglyMeasurable f).measurable.comp (preserves_zpow X k).measurable

theorem path_zero (x : X.Ω) : path f x 0 = f x := by
  simp [path]

theorem path_shift : Function.Semiconj (path f) X.T shift := by
  intro x
  funext k
  simp [shift_apply, path, zpow_add]

/-- The shift with the distribution of the entire orbit. -/
def system : System where
  Ω := Path
  μ := X.μ.map (path f)
  T := shift
  preserves := ((measurable_path f).measurePreserving X.μ).of_semiconj
    X.preserves (path_shift f) shift.measurable

def factor : Factor X (system f) where
  π := path f
  law := (measurable_path f).measurePreserving X.μ
  intertwines := Eventually.of_forall (path_shift f)

theorem memLp_zero : MemLp (fun y : Path => y 0) 2 (X.μ.map (path f)) := by
  refine (memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable
    (measurable_path f).aemeasurable).mpr ?_
  simpa only [Function.comp_def, path_zero] using Lp.memLp f

/-- Evaluation at time zero recovers the generating vector. -/
def timeZero : (system f).H := (memLp_zero f).toLp _

theorem pull_timeZero : (factor f).pull (timeZero f) = f := by
  change Lp.compMeasurePreserving (path f) (measurable_path f |>.measurePreserving X.μ)
    ((memLp_zero f).toLp _) = f
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall (path_zero f))

variable {f} {n : Times}

private theorem koopman_iterate (X : System) (m : ℕ) (g : X.H) :
    (X.U ^ m) g = Lp.compMeasurePreserving (X.T^[m]) (X.preserves.iterate m) g := by
  induction m with
  | zero => exact (Lp.compMeasurePreserving_id_apply g).symm
  | succ m ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih]
    exact (Lp.compMeasurePreserving_comp_apply g (X.preserves.iterate m) X.preserves).symm

private theorem path_iterate (f : X.H) (x : X.Ω) (m : ℕ) (k : ℤ) :
    path f (X.T^[m] x) k = f (X.T^[m] (((X.T.toEquiv : Equiv.Perm X.Ω) ^ k) x)) := by
  have h := Equiv.Perm.zpow_apply_comm (X.T.toEquiv : Equiv.Perm X.Ω) k (m : ℤ) (x := x)
  rw [zpow_natCast] at h
  exact congrArg f h

/-- A single subsequence suffices for all coordinates. Translate the conull
set of convergence at time zero by each of the countably many integer powers. -/
theorem exists_subseq_path_ae (hf : Rigid X n f) {s : Times} (hs : Tendsto s atTop atTop) :
    ∃ t : Times, StrictMono t ∧ ∀ᵐ x ∂X.μ,
      Tendsto (fun j => path f (X.T^[n (s (t j))] x)) atTop (𝓝 (path f x)) := by
  have hm : TendstoInMeasure X.μ (fun j => f ∘ X.T^[n j]) atTop f := by
    refine (tendstoInMeasure_of_tendsto_Lp hf).congr_left fun j => ?_
    rw [koopman_iterate]
    exact Lp.coeFn_compMeasurePreserving f (X.preserves.iterate (n j))
  obtain ⟨t, ht, ha⟩ := (hm.comp hs).exists_seq_tendsto_ae
  refine ⟨t, ht, ?_⟩
  simp only [tendsto_pi_nhds, path_iterate]
  exact ae_all_iff.mpr fun k => (preserves_zpow X k).quasiMeasurePreserving.ae ha

private theorem rigid_continuous (hf : Rigid X n f) (g : BoundedContinuousFunction Path ℂ) :
    Rigid (system f) n (BoundedContinuousFunction.toLp 2 (X.μ.map (path f)) ℂ g) := by
  apply ((factor f).pull_rigid_iff n _).mp
  have hg : MemLp (g ∘ path f) 2 X.μ :=
    MemLp.of_bound (g.continuous.measurable.comp (measurable_path f)).aestronglyMeasurable
      ‖g‖ (Eventually.of_forall fun x => g.norm_coe_le_norm (path f x))
  change Rigid X n (hg.toLp _)
  let F := fun j => (g ∘ path f) ∘ X.T^[n j]
  have hF (j : ℕ) : MemLp (F j) 2 X.μ :=
    hg.comp_measurePreserving (X.preserves.iterate (n j))
  have hmeas (j : ℕ) := (hF j).aestronglyMeasurable
  have hui : UnifIntegrable F 2 X.μ := by
    refine (unifIntegrable_const (by norm_num : 1 ≤ (2 : ENNReal)) ENNReal.ofNat_ne_top
      (memLp_const (‖g‖ : ℂ))).ae_mono hmeas fun j => Eventually.of_forall fun x => ?_
    apply eNorm_le_iff_norm_le.mpr
    exact (g.norm_coe_le_norm _).trans_eq (by simp)
  simp only [Rigid, koopman_iterate, Lp.toLp_compMeasurePreserving]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF _ hg).mpr ?_
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨t, -, ht⟩ := exists_subseq_path_ae hf hs
  refine ⟨t, tendsto_Lp_finite_of_tendsto_ae (by norm_num) ENNReal.ofNat_ne_top
    (fun j => hmeas (s (t j))) hg (hui.comp (s ∘ t)) ?_⟩
  filter_upwards [ht] with x hx
  exact (g.continuous.tendsto (path f x)).comp hx

/-- Equicontinuity of the powers extends return from the bounded continuous
observables to the whole L² space of the orbit law. -/
theorem rigid (hf : Rigid X n f) (g : (system f).H) : Rigid (system f) n g := by
  have he := LipschitzWith.uniformEquicontinuous
    (fun j : ℕ => ⇑((system f).U ^ n j)) 1 fun j => ((system f).U ^ n j).isometry.lipschitzWith
  have hd := BoundedContinuousFunction.toLp_denseRange ℂ (X.μ.map (path f)) ℂ
    (p := 2) ENNReal.ofNat_ne_top
  refine (he.equicontinuous g).tendsto_of_mem_closure
    (continuous_id.continuousWithinAt) ?_ (hd g)
  rintro _ ⟨u, rfl⟩
  exact rigid_continuous hf u

/-- Even an unbounded measurable function of the path returns in measure.
Embed its values in the unit ball to apply the L² result, then reflect
almost everywhere subsequence convergence through the embedding. -/
theorem tendstoInMeasure_path (hf : Rigid X n f) {g : Path → ℂ} (hg : Measurable g) :
    TendstoInMeasure X.μ (fun j => (g ∘ path f) ∘ X.T^[n j]) atTop (g ∘ path f) := by
  let φ := fun z : ℂ => (Homeomorph.unitBall z : ℂ)
  have hφ : IsEmbedding φ := IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding
  have hb : MemLp (φ ∘ g) 2 (X.μ.map (path f)) := by
    refine MemLp.of_bound (hφ.continuous.measurable.comp hg).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun y =>
      (mem_ball_zero_iff.mp (Homeomorph.unitBall (g y)).property).le
  have hr := ((factor f).pull_rigid_iff n _).mpr (rigid hf (hb.toLp _))
  have h := hb.comp_measurePreserving ((measurable_path f).measurePreserving X.μ)
  let F := fun j => ((φ ∘ g) ∘ path f) ∘ X.T^[n j]
  have hF (j : ℕ) : MemLp (F j) 2 X.μ := h.comp_measurePreserving (X.preserves.iterate (n j))
  change Rigid X n (h.toLp _) at hr
  simp only [Rigid, koopman_iterate, Lp.toLp_compMeasurePreserving] at hr
  have hm : TendstoInMeasure X.μ F atTop ((φ ∘ g) ∘ path f) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF _ h).mp hr)
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun j =>
    ((hg.comp (measurable_path f)).comp (X.preserves.iterate (n j)).measurable
      ).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨t, ht, ha⟩ := (hm.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨t, ht, ha.mono fun _ hx => hφ.tendsto_nhds_iff.mpr hx⟩

end OrbitFactor

variable {X : System} {n : Times}

/-- A nonconstant returning vector is the pullback of a nonconstant vector
on a factor on which every vector returns along the original sequence. -/
theorem Rigid.exists_rigid_factor {f : X.H} (hf : Rigid X n f) (hnc : f ∉ X.consts) :
    ∃ (B : System) (p : Factor X B) (g : B.H),
      p.pull g = f ∧ g ∉ B.consts ∧ ∀ v : B.H, Rigid B n v := by
  refine ⟨OrbitFactor.system f, OrbitFactor.factor f, OrbitFactor.timeZero f,
    OrbitFactor.pull_timeZero f, ?_, OrbitFactor.rigid hf⟩
  rw [← (OrbitFactor.factor f).pull_const_iff, OrbitFactor.pull_timeZero]
  exact hnc

/-- The fixed-sequence characterization does not require divergence of the times. -/
theorem trivialAt_iff_no_rigid_factor (X : System) (n : Times) :
    TrivialAt X n ↔ ¬ ∃ (B : System) (_p : Factor X B),
      (∃ g : B.H, g ∉ B.consts) ∧ ∀ v : B.H, Rigid B n v := by
  constructor
  · rintro h ⟨B, p, ⟨g, hg⟩, hr⟩
    exact hg (p.trivialAt h g (hr g))
  · intro h f hf
    by_contra hnc
    obtain ⟨B, p, g, -, hg, hr⟩ := hf.exists_rigid_factor hnc
    exact h ⟨B, p, ⟨g, hg⟩, hr⟩

/-- Mild mixing is equivalent to the absence of a nontrivial rigid factor.
The sequence witnessing rigidity is common to all vectors of the factor. -/
theorem mild_iff_no_rigid_factor (X : System) :
    Mild X ↔ ¬ ∃ (B : System) (_p : Factor X B),
      (∃ g : B.H, g ∉ B.consts) ∧
      ∃ n : Times, Tendsto n atTop atTop ∧ ∀ v : B.H, Rigid B n v := by
  constructor
  · rintro h ⟨B, p, hg, n, hn, hr⟩
    exact (trivialAt_iff_no_rigid_factor X n).mp (h n hn) ⟨B, p, hg, hr⟩
  · intro h n hn
    apply (trivialAt_iff_no_rigid_factor X n).mpr
    rintro ⟨B, p, hg, hr⟩
    exact h ⟨B, p, hg, n, hn, hr⟩

end RigidProducts
