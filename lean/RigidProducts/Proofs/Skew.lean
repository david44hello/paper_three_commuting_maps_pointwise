-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import RigidProducts.Defs.Core

@[expose] public section

/-!
# The two circle extensions

We use paths indexed by all integers. For the path law it is convenient to work
backwards. The recovery map is affine and onto, so it sends Haar probability on
paths to Haar probability on the increments and the starting value.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

namespace RigidProducts.Skew

abbrev Base := ℤ → UnitAddCircle
abbrev Extension := Base × UnitAddCircle
abbrev Relative := Extension × UnitAddCircle

abbrev baseLaw : Measure Base := Measure.infinitePi (fun _ : ℤ => haar)
abbrev extensionLaw : Measure Extension := baseLaw.prod haar
abbrev relativeLaw : Measure Relative := extensionLaw.prod haar

def shift (b : Base) : Base := fun n => b (n + 1)

def skew (c : UnitAddCircle) (x : Extension) : Extension :=
  (shift x.1, x.2 + x.1 0 + c)

/-- Move forward by adding an increment and backward by undoing it. -/
def path (c : UnitAddCircle) (x : Extension) (n : ℤ) : UnitAddCircle :=
  Int.inductionOn' (motive := fun _ => UnitAddCircle) n 0 x.2
    (fun k _ u => u + x.1 k + c)
    (fun k _ u => u - c - x.1 (k - 1))

@[simp] theorem path_zero (c : UnitAddCircle) (x : Extension) : path c x 0 = x.2 := by
  unfold path
  rw [Int.inductionOn'_self]

theorem path_succ (c : UnitAddCircle) (x : Extension) (n : ℤ) :
    path c x (n + 1) = path c x n + x.1 n + c := by
  rcases le_or_gt 0 n with h | h
  · unfold path
    rw [Int.inductionOn'_add_one h]
  · have hp : path c x (n + 1 - 1) = path c x (n + 1) - c - x.1 (n + 1 - 1) := by
      unfold path
      rw [Int.inductionOn'_sub_one (by omega : n + 1 ≤ 0)]
    rw [add_sub_cancel_right] at hp
    rw [hp, sub_add_cancel, sub_add_cancel]

theorem path_pred (c : UnitAddCircle) (x : Extension) (n : ℤ) :
    path c x (n - 1) = path c x n - c - x.1 (n - 1) := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← path_succ, sub_add_cancel]

theorem path_unique (c : UnitAddCircle) (x : Extension) (p : Base) (h : p 0 = x.2)
    (hs : ∀ n, p (n + 1) = p n + x.1 n + c) : p = path c x := by
  funext n
  induction n using Int.inductionOn' (b := 0) with
  | zero => exact h.trans (path_zero c x).symm
  | succ k _ ih => rw [hs, path_succ, ih]
  | pred k _ ih =>
    rw [path_pred, ← ih, eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← hs, sub_add_cancel]

def recover (c : UnitAddCircle) (p : Base) : Extension :=
  (fun n => p (n + 1) - c - p n, p 0)

@[simp] theorem recover_path (c : UnitAddCircle) (x : Extension) :
    recover c (path c x) = x := by
  ext n <;> simp [recover, path_succ]

@[simp] theorem path_recover (c : UnitAddCircle) (p : Base) :
    path c (recover c p) = p := by
  symm
  apply path_unique c _ _ rfl
  intro n
  simp [recover]

@[fun_prop] theorem continuous_shift : Continuous shift := by
  unfold shift
  fun_prop

@[fun_prop] theorem continuous_skew (c : UnitAddCircle) : Continuous (skew c) := by
  unfold skew
  fun_prop

@[fun_prop] theorem continuous_path (c : UnitAddCircle) : Continuous (path c) := by
  apply continuous_pi
  intro n
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp only [path_zero]; exact continuous_snd
  | succ k _ ih => simp only [path_succ]; exact (ih.add (by fun_prop)).add continuous_const
  | pred k _ ih => simp only [path_pred]; exact (ih.sub continuous_const).sub (by fun_prop)

@[fun_prop] theorem continuous_recover (c : UnitAddCircle) : Continuous (recover c) := by
  unfold recover
  fun_prop

/-- The path and its inverse are continuous, including at negative times. -/
def pathEquiv (c : UnitAddCircle) : Extension ≃ᵐ Base where
  toFun := path c
  invFun := recover c
  left_inv := recover_path c
  right_inv := path_recover c
  measurable_toFun := (continuous_path c).measurable
  measurable_invFun := (continuous_recover c).measurable

theorem path_skew (c : UnitAddCircle) (x : Extension) :
    path c (skew c x) = shift (path c x) := by
  symm
  apply path_unique
  · exact (path_succ c x 0).trans (by rw [path_zero]; rfl)
  · intro n
    exact path_succ c x (n + 1)

private theorem haar_of_invariant {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ.IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
    (by simp) (by simp) (by simp)

theorem baseLaw_haar : baseLaw.IsAddHaarMeasure := by
  have : baseLaw.IsAddLeftInvariant := by
    constructor
    intro b
    exact (Measure.infinitePi_map_pi (fun _ : ℤ => haar)
      (f := fun i u => b i + u) (fun i => (measurePreserving_add_left haar (b i)).measurable)).trans
      (congrArg Measure.infinitePi (funext fun i => (measurePreserving_add_left haar (b i)).map_eq))
  exact haar_of_invariant baseLaw

theorem recover_translate (c : UnitAddCircle) (x : Extension) (p : Base) :
    recover c (path 0 x + p) = x + recover c p := by
  apply Prod.ext
  · funext n
    simp only [recover, Pi.add_apply, path_succ, Prod.fst_add]
    abel
  · simp [recover]

theorem measurePreserving_recover (c : UnitAddCircle) :
    MeasurePreserving (recover c) baseLaw extensionLaw := by
  have := baseLaw_haar
  have hm := (continuous_recover c).measurable
  have : (baseLaw.map (recover c)).IsAddLeftInvariant := by
    constructor
    intro x
    rw [Measure.map_map (measurable_const_add x) hm,
      show (x + ·) ∘ recover c = recover c ∘ (path 0 x + ·) from
        funext fun p => (recover_translate c x p).symm,
      ← Measure.map_map hm (measurable_const_add (path 0 x)),
      (measurePreserving_add_left baseLaw (path 0 x)).map_eq]
  have := haar_of_invariant (baseLaw.map (recover c))
  exact ⟨hm, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem measurePreserving_path (c : UnitAddCircle) :
    MeasurePreserving (path c) extensionLaw baseLaw :=
  MeasurePreserving.symm (pathEquiv c).symm (measurePreserving_recover c)

theorem path_marginal (c : UnitAddCircle) (n : ℤ) :
    MeasurePreserving (fun x => path c x n) extensionLaw haar :=
  (measurePreserving_eval_infinitePi (fun _ : ℤ => haar) n).comp (measurePreserving_path c)

theorem path_independent (c : UnitAddCircle) :
    iIndepFun (fun n x => path c x n) extensionLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => (path_marginal c n).measurable)]
  exact (measurePreserving_path c).map_eq.trans
    (congrArg Measure.infinitePi (funext fun n => (path_marginal c n).map_eq.symm))

/-- This applies in particular to intervals crossing time zero. -/
theorem path_finite_law (c : UnitAddCircle) (I : Finset ℤ) :
    MeasurePreserving (fun x => I.restrict (path c x)) extensionLaw
      (Measure.pi fun _ : I => haar) := by
  have hr : MeasurePreserving I.restrict baseLaw (Measure.pi fun _ : I => haar) :=
    ⟨I.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℤ => haar)⟩
  exact hr.comp (measurePreserving_path c)

theorem measurePreserving_shift : MeasurePreserving shift baseLaw baseLaw := by
  refine ⟨continuous_shift.measurable, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => haar) (Equiv.subRight (1 : ℤ))
  convert h using 2
  funext b n
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, shift, Equiv.subRight]

theorem recover_shift (c : UnitAddCircle) (p : Base) :
    recover c (shift p) = skew c (recover c p) := by
  rw [← path_recover c p, ← path_skew, recover_path, recover_path]

theorem measurePreserving_skew (c : UnitAddCircle) :
    MeasurePreserving (skew c) extensionLaw extensionLaw :=
  (measurePreserving_recover c).of_semiconj measurePreserving_shift (recover_shift c)
    (continuous_skew c).measurable

/-- Each extension is isomorphic to the two-sided independent Haar shift. -/
theorem skew_bernoulli (c : UnitAddCircle) :
    ∃ e : Extension ≃ᵐ Base, MeasurePreserving e extensionLaw baseLaw ∧
      Semiconj e (skew c) shift :=
  ⟨pathEquiv c, measurePreserving_path c, path_skew c⟩

/-! ## The product over the common base -/

/-- We use coordinates `((b,u),v)` and the law `(baseLaw.prod haar).prod haar`. -/
def relative (a : UnitAddCircle) (x : Relative) : Relative :=
  (skew 0 x.1, x.2 + x.1.1 0 + a)

def second (x : Relative) : Extension := (x.1.1, x.2)

theorem common_base (x : Relative) : x.1.1 = (second x).1 := rfl

theorem relative_fst (a : UnitAddCircle) : Semiconj Prod.fst (relative a) (skew 0) :=
  fun _ => rfl

theorem relative_second (a : UnitAddCircle) : Semiconj second (relative a) (skew a) :=
  fun _ => rfl

theorem relative_marginals : MeasurePreserving Prod.fst relativeLaw extensionLaw ∧
    MeasurePreserving second relativeLaw extensionLaw :=
  ⟨measurePreserving_fst, measurePreserving_fst.prod (MeasurePreserving.id haar)⟩

open scoped ENNReal in
/-- The defining integral identity for the relatively independent product.
Both fiber integrals use the same base path. -/
theorem relative_integral {f g : Extension → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x.1 * g (second x) ∂relativeLaw) =
      ∫⁻ b, (∫⁻ u, f (b, u) ∂haar) * (∫⁻ v, g (b, v) ∂haar) ∂baseLaw := by
  let F : Base × UnitAddCircle × UnitAddCircle → ℝ≥0∞ :=
    fun p => f (p.1, p.2.1) * g (p.1, p.2.2)
  have hm : Measurable F := by unfold F; fun_prop
  refine ((measurePreserving_prodAssoc baseLaw haar haar).lintegral_comp hm).trans ?_
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun b => ?_)
  exact lintegral_prod_mul (hf.comp measurable_prodMk_left).aemeasurable
    (hg.comp measurable_prodMk_left).aemeasurable

def difference (x : Relative) : UnitAddCircle := x.2 - x.1.2

@[fun_prop] theorem continuous_difference : Continuous difference := by
  unfold difference
  fun_prop

theorem difference_relative (a : UnitAddCircle) (x : Relative) :
    difference (relative a x) = difference x + a := by
  simp only [difference, relative, skew]
  abel

/-- Replace the second fiber by its difference from the first. -/
def splitEquiv : Relative ≃ᵐ Relative where
  toFun x := (x.1, difference x)
  invFun y := (y.1, y.2 + y.1.2)
  left_inv x := by simp [difference]
  right_inv x := by simp [difference]
  measurable_toFun := measurable_fst.prodMk continuous_difference.measurable
  measurable_invFun := by
    change Measurable (fun y : Relative => (y.1, y.2 + y.1.2))
    fun_prop

theorem measurePreserving_split : MeasurePreserving splitEquiv relativeLaw relativeLaw := by
  refine (MeasurePreserving.id extensionLaw).skew_product
    (g := fun x v => v - x.2) continuous_difference.measurable ?_
  exact ae_of_all _ fun x => by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right haar (-x.2)).map_eq

theorem measurePreserving_difference : MeasurePreserving difference relativeLaw haar :=
  measurePreserving_snd.comp measurePreserving_split

theorem difference_independent : IndepFun Prod.fst difference relativeLaw := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    continuous_difference.measurable.aemeasurable, relative_marginals.1.map_eq,
    measurePreserving_difference.map_eq]
  exact measurePreserving_split.map_eq

def rotation (a : UnitAddCircle) (u : UnitAddCircle) : UnitAddCircle := u + a

def shiftRotation (a : UnitAddCircle) : Extension → Extension := Prod.map shift (rotation a)

theorem measurePreserving_shiftRotation (a : UnitAddCircle) :
    MeasurePreserving (shiftRotation a) extensionLaw extensionLaw :=
  measurePreserving_shift.prod (measurePreserving_add_right haar a)

/-- Encode the first extension as a Haar path, keeping the difference as the new fiber. -/
def productEquiv : Relative ≃ᵐ Extension :=
  splitEquiv.trans ((pathEquiv 0).prodCongr (MeasurableEquiv.refl UnitAddCircle))

theorem productEquiv_apply (x : Relative) :
    productEquiv x = (path 0 x.1, difference x) := rfl

theorem productEquiv_symm_apply (y : Extension) :
    productEquiv.symm y = (recover 0 y.1, y.2 + y.1 0) := rfl

theorem measurePreserving_productEquiv :
    MeasurePreserving productEquiv relativeLaw extensionLaw :=
  ((measurePreserving_path 0).prod (MeasurePreserving.id haar)).comp measurePreserving_split

theorem product_conjugacy (a : UnitAddCircle) :
    Semiconj productEquiv (relative a) (shiftRotation a) := by
  intro x
  exact Prod.ext (path_skew 0 x.1) (difference_relative a x)

theorem measurePreserving_relative (a : UnitAddCircle) :
    MeasurePreserving (relative a) relativeLaw relativeLaw := by
  refine (measurePreserving_productEquiv.symm productEquiv).of_semiconj
    (measurePreserving_shiftRotation a) ?_ ?_
  · intro y
    apply productEquiv.injective
    rw [MeasurableEquiv.apply_symm_apply, product_conjugacy a (productEquiv.symm y),
      MeasurableEquiv.apply_symm_apply]
  · unfold relative
    exact (show Continuous _ by fun_prop).measurable

theorem relative_ergodic_iff (a : UnitAddCircle) :
    Ergodic (relative a) relativeLaw ↔ Ergodic (shiftRotation a) extensionLaw := by
  have h : productEquiv ∘ relative a ∘ productEquiv.symm = shiftRotation a := by
    funext y
    simp only [Function.comp_apply, product_conjugacy a (productEquiv.symm y),
      MeasurableEquiv.apply_symm_apply]
  rw [← measurePreserving_productEquiv.ergodic_conjugate_iff, h]

/-! ## A nonconstant rigid eigenfunction -/

def character (u : UnitAddCircle) : ℂ := AddCircle.toCircle u

@[fun_prop] theorem continuous_character : Continuous character :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

@[simp] theorem character_zero : character 0 = 1 := by simp [character]

theorem character_add (u v : UnitAddCircle) : character (u + v) = character u * character v := by
  simp [character, AddCircle.toCircle_add]

theorem character_nsmul (u : UnitAddCircle) (n : ℕ) :
    character (n • u) = character u ^ n := by
  simp [character, AddCircle.toCircle_nsmul]

theorem character_injective : Injective character := by
  intro u v h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

def eigenfunction (x : Relative) : ℂ := character (difference x)

@[fun_prop] theorem continuous_eigenfunction : Continuous eigenfunction :=
  continuous_character.comp continuous_difference

@[simp] theorem norm_eigenfunction (x : Relative) : ‖eigenfunction x‖ = 1 :=
  Circle.norm_coe _

theorem eigenfunction_nonconstant (z : ℂ) : ¬ (eigenfunction =ᵐ[relativeLaw] fun _ => z) := by
  have := baseLaw_haar
  intro h
  have he := (continuous_eigenfunction.ae_eq_iff_eq relativeLaw continuous_const).mp h
  obtain ⟨u, hu⟩ := exists_ne (0 : UnitAddCircle)
  apply hu
  apply character_injective
  have h₁ := congrFun he ((0, 0), u)
  have h₀ := congrFun he ((0, 0), 0)
  simpa [eigenfunction, difference] using h₁.trans h₀.symm

theorem eigenfunction_relative (a : UnitAddCircle) (x : Relative) :
    eigenfunction (relative a x) = character a * eigenfunction x := by
  rw [eigenfunction, difference_relative, character_add, mul_comm, eigenfunction]

theorem eigenfunction_iterate (a : UnitAddCircle) (n : ℕ) (x : Relative) :
    eigenfunction ((relative a)^[n] x) = character (n • a) * eigenfunction x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', eigenfunction_relative, ih, succ_nsmul, character_add]
    ring

theorem eigenfunction_memLp : MemLp eigenfunction 2 relativeLaw :=
  MemLp.of_bound continuous_eigenfunction.aestronglyMeasurable 1 (by simp)

def eigenvector : Lp ℂ 2 relativeLaw := eigenfunction_memLp.toLp eigenfunction

theorem eigenvector_nonconstant (z : ℂ) : ¬ (⇑eigenvector =ᵐ[relativeLaw] fun _ => z) :=
  fun h => eigenfunction_nonconstant z (eigenfunction_memLp.coeFn_toLp.symm.trans h)

theorem eigenvector_ne_zero : eigenvector ≠ 0 := by
  intro h
  apply eigenvector_nonconstant 0
  rw [h]
  exact Lp.coeFn_zero _ _ _

/-- The Koopman equation holds in the Hilbert space for every iterate. -/
theorem eigenvector_iterate (a : UnitAddCircle) (n : ℕ) :
    Lp.compMeasurePreserving ((relative a)^[n]) ((measurePreserving_relative a).iterate n)
      eigenvector = character (n • a) • eigenvector := by
  apply Lp.ext
  unfold eigenvector
  rw [Lp.toLp_compMeasurePreserving]
  refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [eigenfunction_memLp.coeFn_toLp] with x hx
  simp only [comp_apply, eigenfunction_iterate, Pi.smul_apply, hx, smul_eq_mul]

theorem eigenvector_relative (a : UnitAddCircle) :
    Lp.compMeasurePreserving (relative a) (measurePreserving_relative a) eigenvector =
      character a • eigenvector := by
  simpa using eigenvector_iterate a 1

def koopman (a : UnitAddCircle) : Module.End ℂ (Lp ℂ 2 relativeLaw) :=
  Lp.compMeasurePreservingₗ ℂ (relative a) (measurePreserving_relative a)

theorem koopman_eigenvector (a : UnitAddCircle) :
    (koopman a).HasEigenvector (character a) eigenvector :=
  ⟨Module.End.mem_eigenspace_iff.mpr (eigenvector_relative a), eigenvector_ne_zero⟩

/-- Differences of widely separated terms of one converging subsequence return to zero. -/
theorem rotation_returns (a : UnitAddCircle) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (fun k => r k • a) atTop (𝓝 0) := by
  obtain ⟨u, m, hm, hu⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => n • a)
  let d (k : ℕ) := m (k + k) - m k
  have hd : ∀ k, k ≤ d k := by
    intro k
    have := hm.add_le_nat k k
    unfold d
    omega
  have htwo : Tendsto (fun k : ℕ => k + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id
  have hlim : Tendsto (fun k => d k • a) atTop (𝓝 0) := by
    have h := (hu.comp htwo).sub hu
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    rw [sub_eq_add_neg]
    exact (sub_nsmul a (hm.monotone (Nat.le_add_right k k))).symm
  obtain ⟨φ, hφ, hdφ⟩ := strictMono_subseq_of_id_le hd
  exact ⟨d ∘ φ, hdφ, hlim.comp hφ.tendsto_atTop⟩

theorem rigid_eigenvector (a : UnitAddCircle) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun k => Lp.compMeasurePreserving ((relative a)^[r k])
        ((measurePreserving_relative a).iterate (r k)) eigenvector) atTop (𝓝 eigenvector) := by
  obtain ⟨r, hr, h⟩ := rotation_returns a
  refine ⟨r, hr, ?_⟩
  have hlim := ((continuous_character.tendsto 0).comp h).smul
    (tendsto_const_nhds (x := eigenvector))
  simpa only [eigenvector_iterate, comp_apply, character_zero, one_smul] using hlim

theorem koopman_rigidity (a : UnitAddCircle) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun k => (koopman a ^ r k) eigenvector) atTop (𝓝 eigenvector) := by
  obtain ⟨r, hr, h⟩ := rigid_eigenvector a
  refine ⟨r, hr, h.congr' (Eventually.of_forall fun k => ?_)⟩
  rw [eigenvector_iterate, character_nsmul]
  exact ((koopman_eigenvector a).pow_apply (r k)).symm

/-! ## Ergodicity

The change of a strictly invariant set under translation of the path has
shift-invariant measure. It vanishes for paths which tend to zero under the
shift and hence, by continuity in measure, for every path. Fubini then
reduces ergodicity to ergodicity of the rotation.
-/

open scoped symmDiff

theorem shift_iterate (b : Base) (n : ℕ) (i : ℤ) : shift^[n] b i = b (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', shift, ih]
    congr 1
    omega

/-- Paths that vanish sufficiently far to the right are dense. -/
theorem dense_shift_to_zero :
    Dense {b : Base | Tendsto (fun n : ℕ => shift^[n] b) atTop (𝓝 0)} := by
  intro b
  let t : ℕ → Base := fun k i => if i ≤ (k : ℤ) then b i else 0
  have ht : Tendsto t atTop (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i.toNat] with k hk
    exact (ite_eq_left (show i ≤ (k : ℤ) by omega)).symm
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun k => ?_)
  change Tendsto (fun n : ℕ => shift^[n] (t k)) atTop (𝓝 0)
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ((k : ℤ) - i).toNat] with n hn
  rw [shift_iterate]
  exact (ite_eq_right (show ¬ i + (n : ℤ) ≤ k by omega)).symm

private def translateBase : C(Base, C(Extension, Extension)) :=
  (⟨fun z => (z.1 + z.2.1, z.2.2), by fun_prop⟩ : C(Base × Extension, Extension)).curry

private theorem translate_preserving (b : Base) :
    MeasurePreserving (translateBase b) extensionLaw extensionLaw := by
  have := baseLaw_haar
  exact (measurePreserving_add_left baseLaw b).prod (MeasurePreserving.id haar)

private theorem extension_regular : extensionLaw.InnerRegularCompactLTTop := by
  have := baseLaw_haar
  have : extensionLaw.IsAddHaarMeasure := inferInstance
  rw [Measure.isAddInvariant_eq_smul_of_compactSpace extensionLaw Measure.addHaar]
  infer_instance

private theorem translation_limit {a : UnitAddCircle} {s : Set Extension}
    (hs : MeasurableSet s) (hinv : shiftRotation a ⁻¹' s = s) {b : Base}
    (hb : Tendsto (fun n : ℕ => shift^[n] b) atTop (𝓝 0)) :
    translateBase b ⁻¹' s =ᵐ[extensionLaw] s := by
  let mass (p : Base) := extensionLaw ((translateBase p ⁻¹' s) ∆ s)
  have step (p : Base) : mass (shift p) = mass p := by
    have hmeas := ((hs.preimage (translate_preserving (shift p)).measurable).symmDiff hs)
    have hcomm : translateBase (shift p) ∘ shiftRotation a = shiftRotation a ∘ translateBase p :=
      rfl
    unfold mass
    rw [← (measurePreserving_shiftRotation a).measure_preimage hmeas.nullMeasurableSet,
      Set.preimage_symmDiff, ← Set.preimage_comp, hcomm, Set.preimage_comp, hinv]
  have hmass (n : ℕ) : mass (shift^[n] b) = mass b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', step, ih]
  have := extension_regular
  have hlim := tendsto_measure_symmDiff_preimage_nhds_zero
    ((translateBase.continuous.tendsto 0).comp hb)
    (Eventually.of_forall fun n => translate_preserving (shift^[n] b))
    (translate_preserving 0) hs.nullMeasurableSet (measure_ne_top _ _)
  have hz : ⇑(translateBase 0) = id := by
    funext x
    change ((0 : Base) + x.1, x.2) = x
    simp
  rw [hz, Set.preimage_id] at hlim
  change Tendsto (fun n => mass (shift^[n] b)) atTop (𝓝 0) at hlim
  simp only [hmass] at hlim
  exact measure_symmDiff_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

theorem invariant_under_base_translation {a : UnitAddCircle} {s : Set Extension}
    (hs : MeasurableSet s) (hinv : shiftRotation a ⁻¹' s = s) (b : Base) :
    (fun x : Extension => (b + x.1, x.2)) ⁻¹' s =ᵐ[extensionLaw] s := by
  have := extension_regular
  have hc := isClosed_setOfPred_preimage_ae_eq translateBase.continuous translate_preserving s
    hs.nullMeasurableSet (measure_ne_top _ _)
  exact (closure_minimal (fun _ hp => translation_limit hs hinv hp) hc) (dense_shift_to_zero b)

/-- After Fubini, one section of an invariant set represents it almost everywhere. -/
theorem invariant_depends_on_rotation {a : UnitAddCircle} {s : Set Extension}
    (hs : MeasurableSet s) (hinv : shiftRotation a ⁻¹' s = s) :
    ∃ t : Set UnitAddCircle, MeasurableSet t ∧ Prod.snd ⁻¹' t =ᵐ[extensionLaw] s := by
  have := baseLaw_haar
  have h₁ : ∀ᵐ x ∂extensionLaw, ∀ᵐ b ∂baseLaw, (b + x.1, x.2) ∈ s ↔ x ∈ s := by
    refine (Measure.ae_ae_comm (p := fun (b : Base) (x : Extension) =>
      (b + x.1, x.2) ∈ s ↔ x ∈ s) ?_).mp ?_
    · apply MeasurableSet.iff
      · exact hs.preimage (show Continuous (fun y : Base × Extension =>
          (y.1 + y.2.1, y.2.2)) by fun_prop).measurable
      · exact hs.preimage measurable_snd
    · exact ae_of_all _ fun b => invariant_under_base_translation hs hinv b
  have h₂ : ∀ᵐ x ∂extensionLaw, ∀ᵐ b ∂baseLaw, (b, x.2) ∈ s ↔ x ∈ s := by
    filter_upwards [h₁] with x hx
    have hm := measurePreserving_add_right baseLaw x.1
    have hp : MeasurableSet {b : Base | (b, x.2) ∈ s ↔ x ∈ s} :=
      (hs.preimage (measurable_id.prodMk measurable_const)).iff (MeasurableSet.const _)
    rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable hp]
    exact hx
  have h₃ : ∀ᵐ b ∂baseLaw, ∀ᵐ x ∂extensionLaw, (b, x.2) ∈ s ↔ x ∈ s := by
    refine (Measure.ae_ae_comm (p := fun (x : Extension) (b : Base) =>
      (b, x.2) ∈ s ↔ x ∈ s) ?_).mp h₂
    apply MeasurableSet.iff
    · exact hs.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    · exact hs.preimage measurable_fst
  obtain ⟨b, hb⟩ := h₃.exists
  exact ⟨Prod.mk b ⁻¹' s, hs.preimage measurable_prodMk_left, hb⟩

theorem shiftRotation_ergodic_iff (a : UnitAddCircle) :
    Ergodic (shiftRotation a) extensionLaw ↔ Ergodic (rotation a) haar := by
  have hp : MeasurePreserving Prod.snd extensionLaw haar := measurePreserving_snd
  have hr : MeasurePreserving (rotation a) haar haar := measurePreserving_add_right haar a
  refine ⟨fun h => hp.ergodic_of_ergodic_semiconj h hr.measurable (fun _ => rfl), fun h => ?_⟩
  apply Ergodic.of_preimage_eq (measurePreserving_shiftRotation a)
  intro s hs hinv
  obtain ⟨t, ht, ht'⟩ := invariant_depends_on_rotation hs hinv
  have he : Prod.snd ⁻¹' (rotation a ⁻¹' t) =ᵐ[extensionLaw] Prod.snd ⁻¹' t := by
    have hw := (measurePreserving_shiftRotation a).quasiMeasurePreserving.preimage_ae_eq ht'
    rw [hinv] at hw
    exact hw.trans ht'.symm
  have htinv : rotation a ⁻¹' t =ᵐ[haar] t := by
    rw [← measure_symmDiff_eq_zero_iff, ← hp.measure_preimage
      (((ht.preimage hr.measurable).symmDiff ht).nullMeasurableSet),
      Set.preimage_symmDiff, measure_symmDiff_eq_zero_iff]
    exact he
  exact ((hp.aeconst_preimage ht.nullMeasurableSet).mpr
    (h.aeconst_set ht.nullMeasurableSet htinv)).congr ht'

theorem rotation_ergodic_iff (a : UnitAddCircle) :
    Ergodic (rotation a) haar ↔ addOrderOf a = 0 := by
  have hv : (volume : Measure UnitAddCircle) = haar := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [haar]
  rw [← hv]
  exact AddCircle.ergodic_add_right

theorem relative_ergodic_iff_infinite_order (a : UnitAddCircle) :
    Ergodic (relative a) relativeLaw ↔ addOrderOf a = 0 := by
  rw [relative_ergodic_iff, shiftRotation_ergodic_iff, rotation_ergodic_iff]

theorem relative_ergodic_iff_irrational (a : ℝ) :
    Ergodic (relative a) relativeLaw ↔ Irrational a := by
  rw [relative_ergodic_iff_infinite_order, ← AddCircle.denseRange_zsmul_iff,
    AddCircle.denseRange_zsmul_coe_iff, div_one]

theorem shift_ergodic : Ergodic shift baseLaw := by
  have h := (relative_ergodic_iff_irrational _).mpr irrational_sqrt_two
  have h' := (relative_ergodic_iff _).mp h
  have hp : MeasurePreserving Prod.fst extensionLaw baseLaw := measurePreserving_fst
  exact hp.ergodic_of_ergodic_semiconj h' continuous_shift.measurable (fun _ => rfl)

theorem skew_ergodic (c : UnitAddCircle) : Ergodic (skew c) extensionLaw :=
  (measurePreserving_recover c).ergodic_of_ergodic_semiconj shift_ergodic
    (continuous_skew c).measurable (recover_shift c)

theorem eigenvalue_aperiodic {a : ℝ} (ha : Irrational a) {n : ℕ} (hn : 0 < n) :
    character a ^ n ≠ 1 := by
  intro h
  have hz : n • (a : UnitAddCircle) = 0 := by
    apply character_injective
    rw [character_nsmul, h, character_zero]
  have ho := (relative_ergodic_iff_infinite_order _).mp
    ((relative_ergodic_iff_irrational a).mpr ha)
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ho, zero_dvd_iff] at hz
  exact hn.ne' hz

/-- The first example, including the two isomorphisms and norm recurrence in L². -/
theorem first_example {a : ℝ} (ha : Irrational a) :
    (∀ c, MeasurePreserving (pathEquiv c) extensionLaw baseLaw ∧
      Semiconj (pathEquiv c) (skew c) shift) ∧
    MeasurePreserving productEquiv relativeLaw extensionLaw ∧
    Semiconj productEquiv (relative a) (shiftRotation a) ∧
    Ergodic (relative a) relativeLaw ∧
    (koopman a).HasEigenvector (character a) eigenvector ∧
    (∀ z : ℂ, ¬ (⇑eigenvector =ᵐ[relativeLaw] fun _ => z)) ∧
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun k => (koopman a ^ r k) eigenvector) atTop (𝓝 eigenvector) :=
  ⟨fun c => ⟨measurePreserving_path c, path_skew c⟩, measurePreserving_productEquiv,
    product_conjugacy a, (relative_ergodic_iff_irrational a).mpr ha,
    koopman_eigenvector a, eigenvector_nonconstant, koopman_rigidity a⟩

end RigidProducts.Skew
