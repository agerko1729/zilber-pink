import ZilberPink.FrameTaylorCenters
import ZilberPink.FrameConjugateRegularity
import ZilberPink.ArithmeticFramePoles
import ZilberPink.ArithmeticJets.Gauss

/-!
# Differentiation in the base coordinate of an arithmetic cover

To differentiate a regular function we need simple polynomial equations
at every sheet, including over transcendental centers. A perturbation
with rational coefficients can separate two lists of values at once.
-/

namespace ZilberPink.ArithmeticFrame

open Set Function Filter RiemannCover FrameTaylor
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {h : M.IsArithmetic} {f g : M.Ω → ℂ}

private theorem avoid_eq (a b c d : ℂ) (h : a ≠ b ∨ c ≠ d) :
    ∀ᶠ j : ℕ in cofinite, a + j * c ≠ b + j * d := by
  by_cases e : c = d
  · subst d
    exact .of_forall fun _ hh => (h.resolve_right (not_not.mpr rfl)) (add_right_cancel hh)
  have he : (fun j : ℕ => (j:ℂ)) ⁻¹' {(b-a)/(c-d)} |>.Finite :=
    (finite_singleton _).preimage Nat.cast_injective.injOn
  filter_upwards [he.compl_mem_cofinite] with j hj hh
  apply hj
  apply (eq_div_iff (sub_ne_zero.mpr e)).mpr
  linear_combination hh

/-- No algebraicity of the selected center is required. -/
theorem separates_twice (h : M.IsArithmetic) (f : M.Ω → ℂ) (x : M.Ω) :
    ∃ g, Good h g ∧ Separates M g x ∧ Separates M (fun y => f y + g y) x := by
  classical
  have hs (s : Finset M.Ω) (hne : x ∉ s) : ∃ g, Good h g ∧
      ∀ y ∈ s, g y ≠ g x ∧ f y + g y ≠ f x + g x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, Good.zero h, by simp⟩
    | @insert y s _ ih =>
      obtain ⟨g, hg, he⟩ := ih (fun hh => hne (Finset.mem_insert_of_mem hh))
      have hxy : y ≠ x := fun e => hne (e ▸ Finset.mem_insert_self _ _)
      obtain ⟨i, hi⟩ := not_forall.mp (fun hh => hxy (M.F.pos_inj (funext hh)))
      let c := fun z => M.F.pos z i
      let u := fun (j : ℕ) z => g z + (j : ℂ) * c z
      have ht (z : M.Ω) (hz : z ∈ insert y s) :
          ∀ᶠ j : ℕ in cofinite, u j z ≠ u j x ∧ f z + u j z ≠ f x + u j x := by
        have hr : (g z ≠ g x ∧ f z + g z ≠ f x + g x) ∨ c z ≠ c x := by
          rcases Finset.mem_insert.mp hz with rfl | hh
          · exact .inr hi
          exact .inl (he z hh)
        filter_upwards [avoid_eq _ _ _ _ (hr.imp_left And.left),
          avoid_eq _ _ _ _ (hr.imp_left And.right)] with j hj hj'
        exact ⟨hj, by simpa only [u, add_assoc] using hj'⟩
      obtain ⟨j,hj⟩ := ((eventually_all_finset _).mpr ht).exists
      refine ⟨u j, ?_, hj⟩
      simpa [u, c] using hg.add ((Good.const h (j : K)).mul (Good.coord h i))
  obtain ⟨g,hg,he⟩ := hs ((M.S.fiber (M.π x)).erase x) (by simp)
  have hy (y : M.Ω) (hπ : M.π y = M.π x) (hne : y ≠ x) :=
    he y (Finset.mem_erase.mpr ⟨hne,(M.S.mem_fiber _ _).mpr hπ⟩)
  exact ⟨g, hg, fun y a b => (hy y a b).1, fun y a b => (hy y a b).2⟩

/-- Differentiate in the coordinate downstairs, using the analytic
local inverse through the current point. -/
def diff (M : Model P n) (f : M.Ω → ℂ) (x : M.Ω) := deriv (along M x f) 0

theorem Regular.along (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) :
    AnalyticAt ℂ (ArithmeticFrame.along M x f) 0 :=
  (hf.analytic_chart h x).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)

private theorem diff_add (hf : Regular M f) (hg : Regular M g) (h : M.IsArithmetic) (x : M.Ω) :
    diff M (fun y => f y + g y) x = diff M f x + diff M g x :=
  deriv_add (hf.along h x).differentiableAt (hg.along h x).differentiableAt

private theorem diff_mul (hf : Regular M f) (hg : Regular M g) (h : M.IsArithmetic) (x : M.Ω) :
    diff M (fun y => f y * g y) x = diff M f x * g x + f x * diff M g x := by
  change deriv (along M x f * along M x g) 0 = _
  rw [deriv_mul (hf.along h x).differentiableAt (hg.along h x).differentiableAt, along_zero, along_zero]
  rfl

theorem along_proj (M : Model P n) (x : M.Ω) :
    along M x (fun y => (M.π y).val) =ᶠ[𝓝 0] fun t => (M.π x).val + t := by
  let T := M.S.A.chart x
  have ht : Tendsto (fun t : ℂ => (M.π x).val + t) (𝓝 0) (𝓝 (M.π x).val) := by
    simpa using ((continuous_const (y := (M.π x).val)).add continuous_id).tendsto (0:ℂ)
  filter_upwards [ht.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem x)))] with t ht
  exact T.proj _ ht

open Polynomial in
private theorem diff_poly (q : Ring) (x : M.Ω) :
    diff M (fun y => evaluate M y q) x = evaluate M x q.derivative := by
  have he : along M x (fun y => evaluate M y q) =ᶠ[𝓝 0] fun t =>
      (q.map inc).eval ((M.π x).val + t) := by
    filter_upwards [along_proj M x] with t ht
    change q.eval₂ inc (along M x (fun y => (M.π y).val) t) = _
    rw [ht, eval_map]
  unfold diff
  rw [he.deriv_eq]
  have hv := ((q.map inc).hasDerivAt ((M.π x).val + 0)).comp 0
    ((hasDerivAt_id 0).const_add (M.π x).val)
  simpa [evaluate, derivative_map, eval_map, Function.comp_def] using hv.deriv

private def atSheet (M : Model P n) (f : M.Ω → ℂ) (q : Biv) : M.Ω → ℂ :=
  fun x => place (M.π x).val (f x) q

open Polynomial in
private theorem Good.bivariate (hf : Good h f) (q : Biv) : Good h (atSheet M f q) := by
  induction q using Polynomial.induction_on with
  | C a => unfold atSheet; simpa [atSheet, place, evaluate] using Good.poly h a
  | add p q hp hq => unfold atSheet; simpa only [atSheet, map_add] using hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ←mul_assoc]
    unfold atSheet
    simpa [atSheet, place] using ih.mul hf

open Polynomial in
private theorem diff_sheet (hf : Good h f) (q : Biv) :
    ∃ g, Good h g ∧ ∀ x, diff M (atSheet M f q) x = g x + atSheet M f q.derivative x * diff M f x := by
  induction q using Polynomial.induction_on with
  | C a =>
    refine ⟨_, Good.poly h a.derivative, fun x => ?_⟩
    unfold atSheet
    simpa [atSheet, place, evaluate] using diff_poly a x
  | add p q hp hq =>
    obtain ⟨a,ha,he⟩ := hp
    obtain ⟨b,hb,he'⟩ := hq
    refine ⟨_, ha.add hb, fun x => ?_⟩
    have hh := diff_add (hf.bivariate p).regular (hf.bivariate q).regular h x
    rw [he,he'] at hh
    unfold atSheet
    simp only [atSheet, map_add] at hh ⊢
    rw [hh]
    ring
  | monomial n a ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_, hg.mul hf, fun x => ?_⟩
    rw [pow_succ, ←mul_assoc, derivative_mul, derivative_X, mul_one]
    have hh := diff_mul (hf.bivariate (C a * X^n)).regular hf.regular h x
    rw [he] at hh
    unfold atSheet
    simp only [atSheet, map_mul, map_add, place, coe_eval₂RingHom, eval₂_X] at hh ⊢
    rw [hh]
    ring


private theorem regular_of_fraction (hx : ∀ x, ∃ a b : M.Ω → ℂ,
    Regular M a ∧ Regular M b ∧ b x ≠ 0 ∧ ∀ y, a y = f y * b y) : Regular M f := by
  intro x
  obtain ⟨a,b,ha,hb,hn,he⟩ := hx x
  obtain ⟨p,q,hq,hp⟩ := ha x
  obtain ⟨u,v,hv,hu⟩ := hb x
  have hn' : ev M x u ≠ 0 := by rw [hu]; exact mul_ne_zero hn hv
  refine ⟨p*v, q*u, by rw [map_mul]; exact mul_ne_zero hq hn', fun y => ?_⟩
  rw [map_mul, map_mul, hp, hu, he]
  ring

private theorem separated_diff (hf : Good h f) {x : M.Ω} (hx : Separates M f x) :
    ∃ a b, Good h a ∧ Good h b ∧ b x ≠ 0 ∧ ∀ y, a y = diff M f y * b y := by
  obtain ⟨p, hp, hn⟩ := hf.equation hx
  obtain ⟨a,ha,he⟩ := diff_sheet hf p
  have hz : atSheet M f p = fun _ => 0 := funext hp
  rw [hz] at he
  refine ⟨_, _, (Good.const h (-1)).mul ha, hf.bivariate p.derivative, hn, fun y => ?_⟩
  have hh := he y
  change deriv (fun _ : ℂ => (0 : ℂ)) 0 = _ at hh
  rw [deriv_const] at hh
  simp only [map_neg, map_one, neg_one_mul]
  linear_combination hh

private theorem Good.sub' (hf : Good h f) (hg : Good h g) : Good h (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add ((Good.const h (-1)).mul hg)

theorem Good.diff_regular (hf : Good h f) : Regular M (diff M f) := by
  apply regular_of_fraction
  intro x
  obtain ⟨g,hg,hg',hh⟩ := separates_twice h f x
  obtain ⟨a,b,ha,hb,hn,he⟩ := separated_diff (hf.add hg) hh
  obtain ⟨u,v,hu,hv,hv',he'⟩ := separated_diff hg hg'
  refine ⟨_, _, ((ha.mul hv).sub' (hu.mul hb)).regular, (hb.mul hv).regular,
    mul_ne_zero hn hv', fun y => ?_⟩
  rw [he, he', diff_add hf.regular hg.regular h]
  ring

/-- Differentiation preserves arithmetic regularity on the whole cover,
without connectedness or a uniform global separating polynomial. -/
theorem Regular.diff (hf : Regular M f) (h : M.IsArithmetic) :
    Regular M (ArithmeticFrame.diff M f) := by
  apply regular_of_fraction
  intro x
  obtain ⟨p,q,hq,hp⟩ := hf x
  let a := fun y => ev M y p
  let b := fun y => ev M y q
  have ha : Good h a := Good.polynomial (Good.coord h) p
  have hb : Good h b := Good.polynomial (Good.coord h) q
  have hh := (Good.const h (-1)).regular.mul (hf.mul hb.diff_regular)
  refine ⟨_, _, ha.diff_regular.add hh, hb.regular, hq, fun y => ?_⟩
  rw [show a = (fun z => f z * b z) from funext hp, diff_mul hf hb.regular h]
  simp

end
end ZilberPink.ArithmeticFrame

namespace ZilberPink.ArithmeticFrame

open Set Function Filter RiemannCover FrameTaylor OrbitDescent.Jet
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {N : Model P m}
    {f g : M.Ω → ℂ}

private def branch (M : Model P n) (x : M.Ω) (t : ℂ) :=
  (M.S.A.chart x).lift ((M.π x).val + t)

private theorem branch_limit (M : Model P n) (x : M.Ω) :
    Tendsto (branch M x) (𝓝 0) (𝓝 x) := by
  have hc : Continuous (branch M x) := (M.S.A.chart x).cont.comp (continuous_const.add continuous_id)
  have hz : branch M x 0 = x := by
    unfold branch
    rw [add_zero]
    exact (M.S.A.chart x).recover (M.S.A.mem x)
  simpa [hz] using hc.tendsto 0

theorem along_arrow (A : Arrow M N) (x : M.Ω) (f : N.Ω → ℂ) :
    along M x (f ∘ A.map) =ᶠ[𝓝 0] along N (A.map x) f := by
  let T := N.S.A.chart (A.map x)
  have ht := (A.continuous.tendsto x).comp (branch_limit M x)
  filter_upwards [ht.eventually (T.open_image.eventually_mem (N.S.A.mem (A.map x))),
    along_proj M x] with t hm he
  have hr := T.recover hm
  change T.lift (N.π (A.map (branch M x t))).val = A.map (branch M x t) at hr
  change (M.π (branch M x t)).val = (M.π x).val + t at he
  rw [A.proj, he, ← A.proj x] at hr
  exact congrArg f hr.symm

theorem diff_arrow (A : Arrow M N) (f : N.Ω → ℂ) :
    diff M (f ∘ A.map) = diff N f ∘ A.map :=
  funext fun x => (along_arrow A x f).deriv_eq

theorem along_diff (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) :
    along M x (diff M f) =ᶠ[𝓝 0] deriv (along M x f) := by
  let T := M.S.A.chart x
  filter_upwards [(hf.along h x).eventually_analyticAt, along_proj M x,
    (branch_limit M x).eventually (T.open_image.eventually_mem (M.S.A.mem x))] with t ha he ht
  let y := branch M x t
  change (M.π y).val = (M.π x).val + t at he
  have hc : along M y f =ᶠ[𝓝 0] fun z => along M x f (t+z) := by
    filter_upwards [along_proj M y, (branch_limit M y).eventually (T.open_image.eventually_mem ht)]
      with z hz hx
    have hr := T.recover hx
    change T.lift (M.π (branch M y z)).val = branch M y z at hr
    change (M.π (branch M y z)).val = (M.π y).val + z at hz
    rw [hz, he, add_assoc] at hr
    exact congrArg f hr.symm
  change deriv (along M y f) 0 = _
  rw [hc.deriv_eq]
  simpa using (ha.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id 0).const_add t)
    (add_zero _).symm).deriv

def iterDiff (M : Model P n) (f : M.Ω → ℂ) : ℕ → M.Ω → ℂ
  | 0 => f
  | j+1 => diff M (iterDiff M f j)

def divided (M : Model P n) (f : M.Ω → ℂ) (j : ℕ) (x : M.Ω) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iterDiff M f j x

theorem Regular.iterDiff (hf : Regular M f) (h : M.IsArithmetic) (j : ℕ) :
    Regular M (ArithmeticFrame.iterDiff M f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact ih.diff h

theorem Regular.divided (hf : Regular M f) (h : M.IsArithmetic) (j : ℕ) :
    Regular M (ArithmeticFrame.divided M f j) := by
  unfold ArithmeticFrame.divided
  simpa using (Good.const h (j.factorial : K)⁻¹).regular.mul (hf.iterDiff h j)

private theorem iterDiff_order (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) (j i : ℕ) :
    iteratedDeriv i (along M x (iterDiff M f j)) 0 = iteratedDeriv (i+j) (along M x f) 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [iterDiff, (along_diff (hf.iterDiff h j) h x).iteratedDeriv_eq, ←iteratedDeriv_succ', ih]
    rw [show i+1+j = i+(j+1) by omega]

theorem coeff_divided (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) (j i : ℕ) :
    coeff (along M x (divided M f j)) i = (i+j).choose j * coeff (along M x f) (i+j) := by
  have he : ((i+j).choose j : ℂ) * j.factorial * i.factorial = (i+j).factorial := by
    have eq := Nat.choose_mul_factorial_mul_factorial (show j ≤ i+j by omega)
    rw [Nat.add_sub_cancel] at eq
    exact_mod_cast eq
  change coeff (fun t => (j.factorial : ℂ)⁻¹ * along M x (iterDiff M f j) t) _ = _
  rw [coeff, iteratedDeriv_const_mul_field, iterDiff_order hf h, coeff]
  have hn (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn]
  rw [←he]
  ring

end
end ZilberPink.ArithmeticFrame

/-!
## Taylor series on the sheets above one center
-/

namespace ZilberPink.ArithmeticFrame
open Set Function Filter RiemannCover FrameTaylor
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {N : Model P m}
    {f g : M.Ω → ℂ}

theorem Regular.pull [ConnectedSpace M.Ω] (h : M.IsArithmetic) (h' : N.IsArithmetic)
    (A : Arrow M N) {u : N.Ω → ℂ} (hu : Regular N u) : Regular M (u ∘ A.map) := by
  have ht (s : MvPolynomial (Fin (m+1)) K) : Good h (fun x => ev N (A.map x) s) := by
    have hi := Good.polynomial (Good.coord h') s
    refine ⟨A.controlled hi.controlled, fun σ x => ?_⟩
    rw [A.equivariant h h']
    exact hi.action σ _
  apply regular_of_fraction
  intro x
  obtain ⟨p,q,hq,hp⟩ := hu (A.map x)
  exact ⟨_, _, (ht p).regular, (ht q).regular, hq, fun y => hp (A.map y)⟩

namespace JetBound

open OrbitDescent.Jet (coeff)
variable {u w : ℂ → ℂ}
def series (u : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (coeff u)

theorem series_congr (h : u =ᶠ[𝓝 0] w) : series u = series w := by
  ext j
  simpa only [series, PowerSeries.coeff_mk, scaled, one_pow, one_mul] using scaled_congr 1 h j

theorem series_const (c : ℂ) : series (fun _ => c) = PowerSeries.C c := by
  ext j
  simpa only [series, PowerSeries.coeff_mk, PowerSeries.coeff_C, scaled, one_pow, one_mul]
    using scaled_const 1 c j

theorem series_add (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w 0) :
    series (fun t => u t + w t) = series u + series w := by
  ext j
  simpa only [series, PowerSeries.coeff_mk, map_add, scaled, one_pow, one_mul] using scaled_add 1 hu hw j

theorem series_mul (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w 0) :
    series (fun t => u t * w t) = series u * series w := by
  ext j
  rw [PowerSeries.coeff_mul]
  simp only [series, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff u a * coeff w b)]
  simpa only [scaled, one_pow, one_mul, Nat.succ_eq_add_one] using scaled_mul 1 hu hw j

def expand (M : Model P n) (x : M.Ω) (f : M.Ω → ℂ) := series (along M x f)

theorem expand_mul (hf : Regular M f) (hg : Regular M g) (h : M.IsArithmetic) (x : M.Ω) :
    expand M x (fun y => f y * g y) = expand M x f * expand M x g :=
  series_mul (hf.along h x) (hg.along h x)

theorem expand_add (hf : Regular M f) (hg : Regular M g) (h : M.IsArithmetic) (x : M.Ω) :
    expand M x (fun y => f y + g y) = expand M x f + expand M x g :=
  series_add (hf.along h x) (hg.along h x)

theorem expand_divided (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) (j : ℕ) :
    expand M x (divided M f j) = Jets.hasse j (expand M x f) := by
  ext i
  simpa only [expand, series, PowerSeries.coeff_mk, Jets.coeff_hasse] using coeff_divided hf h x j i

variable (L : FieldOfConstants)
abbrev inclusion := PowerSeries.map (algebraMap L ℂ)
theorem injective : Injective (inclusion L) := PowerSeries.map_injective _ (algebraMap L ℂ).injective

/-- No condition is imposed on the size of a coefficient. -/
structure Defined (M : Model P n) (z : ℂ) (f : M.Ω → ℂ) : Prop where
  regular : Regular M f
  lift : ∀ x, (M.π x).val = z → expand M x f ∈ range (inclusion L)

def value (M : Model P n) (x : M.Ω) (f : M.Ω → ℂ) : PowerSeries L :=
  Function.invFun (inclusion L) (expand M x f)

variable {L} {z : ℂ}

namespace Defined
variable (hf : Defined L M z f) (hg : Defined L M z g) (h : M.IsArithmetic)
    {x : M.Ω} (hx : (M.π x).val = z)

include hf hx in
theorem spec : inclusion L (value L M x f) = expand M x f :=
  Function.invFun_eq (hf.lift x hx)

include h in
theorem const (q : ℚ) : Defined L M z (fun _ => (q:ℂ)) := by
  refine ⟨by simpa using (Good.const h (q:K)).regular, fun x _ => ?_⟩
  refine ⟨PowerSeries.C (q:L), ?_⟩
  rw [inclusion,PowerSeries.map_C,map_ratCast]
  exact (series_const _).symm

include hf hg h in
theorem add : Defined L M z (fun y => f y + g y) := by
  refine ⟨hf.regular.add hg.regular, fun x hx => ⟨value L M x f + value L M x g, ?_⟩⟩
  rw [map_add,hf.spec hx,hg.spec hx, expand_add hf.regular hg.regular h]

include hf hg h in
theorem mul : Defined L M z (fun y => f y * g y) := by
  refine ⟨hf.regular.mul hg.regular, fun x hx => ⟨value L M x f * value L M x g, ?_⟩⟩
  rw [map_mul,hf.spec hx,hg.spec hx, expand_mul hf.regular hg.regular h]

include hf h in
theorem divided (j : ℕ) : Defined L M z (ArithmeticFrame.divided M f j) := by
  refine ⟨hf.regular.divided h j, fun x hx => ⟨Jets.hasse j (value L M x f), ?_⟩⟩
  rw [expand_divided hf.regular h, ←hf.spec hx, Jets.hasse_map]

include hf h in
theorem pull [ConnectedSpace N.Ω] (h' : N.IsArithmetic) (A : Arrow N M) :
    Defined L N z (f ∘ A.map) := by
  refine ⟨Regular.pull h' h A hf.regular, fun y hy => ?_⟩
  have he : expand N y (f ∘ A.map) = expand M (A.map y) f := series_congr (along_arrow A y f)
  rw [he]
  exact hf.lift _ (by rw [A.proj,hy])

end Defined
end JetBound
end
end ZilberPink.ArithmeticFrame

namespace ZilberPink.ArithmeticFrame.JetBound
open Set Function Filter RiemannCover FrameTaylor
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {N : Model P m}
    {f g : M.Ω → ℂ} {L : FieldOfConstants} {z : ℂ}

namespace Defined
variable (hf : Defined L M z f) (hg : Defined L M z g) (h : M.IsArithmetic)
    {x : M.Ω} (hx : (M.π x).val = z)

include hf hg h hx in
theorem value_add : value L M x (fun y => f y + g y) = value L M x f + value L M x g := by
  apply injective L
  rw [(hf.add hg h).spec hx, map_add,hf.spec hx,hg.spec hx,expand_add hf.regular hg.regular h]

include hf hg h hx in
theorem value_mul : value L M x (fun y => f y * g y) = value L M x f * value L M x g := by
  apply injective L
  rw [(hf.mul hg h).spec hx, map_mul,hf.spec hx,hg.spec hx,expand_mul hf.regular hg.regular h]

include hf h hx in
theorem value_divided (j : ℕ) :
    value L M x (ArithmeticFrame.divided M f j) = Jets.hasse j (value L M x f) := by
  apply injective L
  rw [(hf.divided h j).spec hx, Jets.hasse_map, hf.spec hx, expand_divided hf.regular h]

include h hx in
theorem value_const (q : ℚ) :
    value L M x (fun _ => (q:ℂ)) = PowerSeries.C (q:L) := by
  apply injective L
  rw [(const (L:=L) h q).spec hx, inclusion, PowerSeries.map_C, map_ratCast]
  exact series_const _

include hf h in
theorem value_pull [ConnectedSpace N.Ω] (h' : N.IsArithmetic) (A : Arrow N M)
    {y : N.Ω} (hy : (N.π y).val = z) :
    value L N y (f ∘ A.map) = value L M (A.map y) f := by
  apply injective L
  rw [(hf.pull h h' A).spec hy, hf.spec (by rw [A.proj,hy])]
  exact series_congr (along_arrow A y f)

include hf hx in
theorem value_coeff (j : ℕ) :
    (↑(PowerSeries.coeff j (value L M x f)) : ℂ) = OrbitDescent.Jet.coeff (along M x f) j := by
  have he := congrArg (PowerSeries.coeff j) (hf.spec hx)
  simpa [inclusion,expand,series] using he

theorem of_coeff (hu : Regular M f)
    (ht : ∀ y, (M.π y).val = z → ∀ j, OrbitDescent.Jet.coeff (along M y f) j ∈ L) :
    Defined L M z f := by
  refine ⟨hu, fun y hy => ⟨PowerSeries.mk (fun j => (⟨_,ht y hy j⟩ : L)), ?_⟩⟩
  ext j
  simp [inclusion,expand,series]

end Defined
end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.ArithmeticFrame.JetBound
open Set Function Filter RiemannCover FrameTaylor
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {f : M.Ω → ℂ}
    {G : Type} [Group G] [Fintype G] {L : FieldOfConstants} {z : ℂ}

private theorem series_id : series (fun t => t) = PowerSeries.X := by
  ext j
  rw [series,PowerSeries.coeff_mk,PowerSeries.coeff_X]
  unfold OrbitDescent.Jet.coeff
  change iteratedDeriv j id (0:ℂ) / j.factorial = _
  rw [iteratedDeriv_id]
  by_cases h : j = 1 <;> simp [h]

private theorem series_poly (p : Polynomial ℂ) :
    AnalyticAt ℂ (fun t => p.eval t) 0 ∧ series (fun t => p.eval t) = (p : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [Polynomial.eval_C,Polynomial.coe_C] using
      And.intro (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => a) 0) (series_const a)
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Polynomial.coe_add]
    exact ⟨hp.1.add hq.1, by rw [series_add hp.1 hq.1,hp.2,hq.2]⟩
  | monomial n a ih =>
    rw [pow_succ, ←mul_assoc]
    generalize Polynomial.C a * Polynomial.X^n = p at ih ⊢
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.coe_mul,Polynomial.coe_X]
    exact ⟨ih.1.mul analyticAt_id, by rw [series_mul ih.1 (show AnalyticAt ℂ (fun t : ℂ => t) 0
      from analyticAt_id), ih.2, series_id]⟩

private def shift (z : ℂ) (p : Ring) := (p.map inc).comp (Polynomial.C z + Polynomial.X)

private theorem shift_eval (z : ℂ) (p : Ring) (t : ℂ) :
    (shift z p).eval t = p.eval₂ inc (z + t) := by simp [shift,Polynomial.eval_map]

private theorem expand_poly (p : Ring) (x : M.Ω) (hx : (M.π x).val = z) :
    expand M x (fun y => evaluate M y p) = (shift z p : PowerSeries ℂ) := by
  rw [←(series_poly (shift z p)).2]
  apply series_congr
  filter_upwards [along_proj M x] with t he
  change p.eval₂ inc (along M x (fun y => (M.π y).val) t) = _
  rw [he,hx,shift_eval]

variable {v : AbsoluteValue L ℝ} {a : ℝ}

/-- At smooth centers the punctures alone restrict the radius for
invariant functions. Polynomial coefficients need not belong to L. -/
theorem rational_bound [ConnectedSpace M.Ω] (D : Deck M G) (h : M.IsArithmetic)
    (hf : Defined L M z f) (hi : ∀ g x, f (D.act g x) = f x)
    (hna : IsNonarchimedean v) (ha : 0 < a)
    (hp : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-z ∧ a ≤ v c) {x : M.Ω} (hx : (M.π x).val = z) :
    PowerSeries.HasGaussNorm v a (value L M x f) := by
  obtain ⟨q,hq,hf'⟩ := hf.regular.denominator h D
  obtain ⟨p,he⟩ := hf'.descends (by
    intro y w hw
    obtain ⟨g,rfl⟩ := D.transitive y w hw
    change evaluate M y q * f y = evaluate M (D.act g y) q * f (D.act g y)
    rw [hi, evaluate, evaluate, (D.arrow g).proj])
  have hfrac : inclusion L (value L M x f) * (shift z q : PowerSeries ℂ) = (shift z p : PowerSeries ℂ) := by
    rw [hf.spec hx,←expand_poly q x hx,←expand_poly p x hx,mul_comm,
      ←expand_mul (Good.poly h q).regular hf.regular h]
    exact congrArg (expand M x) (funext he).symm
  have hn (t : ℂ) (ht : z + t ∉ P) : (shift z q).eval t ≠ 0 := by
    obtain ⟨y,hy⟩ := projects M ⟨z+t, ht⟩
    rw [shift_eval,←show (M.π y).val = z+t from congrArg Subtype.val hy]
    exact hq y
  have hn' : shift z q ≠ 0 := by
    intro he'
    have hh := hn 0 (by rw [add_zero,←hx]; exact (M.π x).property)
    rw [he',Polynomial.eval_zero] at hh
    exact hh rfl
  refine Jets.rational_radius hna ha hfrac hn' fun t ht => ?_
  obtain ⟨c,hc,hr⟩ := hp _ (not_not.mp fun hu => hn t hu ht)
  exact ⟨c, by change (c:ℂ) = t; rw [hc,add_sub_cancel_left], hr⟩

end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.ArithmeticFrame.JetBound

open Set Function Filter RiemannCover FrameTaylor
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {f g : M.Ω → ℂ}
    {L : FieldOfConstants} {z : ℂ} {v : AbsoluteValue L ℝ} {a : ℝ}

theorem Defined.sum {I : Type} (h : M.IsArithmetic) (s : Finset I) {u : I → M.Ω → ℂ}
    (hu : ∀ i, Defined L M z (u i)) : Defined L M z (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Defined.const (L:=L) (z:=z) h 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih h

structure Bound (v : AbsoluteValue L ℝ) (a : ℝ) (M : Model P n) (z : ℂ) (f : M.Ω → ℂ) : Prop where
  defined : Defined L M z f
  bound : ∀ x, (M.π x).val = z → PowerSeries.HasGaussNorm v a (value L M x f)

namespace Bound
variable (h : M.IsArithmetic) (hna : IsNonarchimedean v) (ha : 0 < a)
    (hf : Bound v a M z f) (hg : Bound v a M z g)

include h in
theorem const (q : ℚ) : Bound v a M z (fun _ => (q:ℂ)) := by
  refine ⟨Defined.const h q, fun x hx => ?_⟩
  rw [Defined.value_const h hx]
  exact Jets.bounded_const _

include h hna ha hf hg in
theorem mul : Bound v a M z (fun x => f x * g x) := by
  refine ⟨hf.defined.mul hg.defined h, fun x hx => ?_⟩
  rw [hf.defined.value_mul hg.defined h hx]
  exact Jets.bounded_mul hna ha.le (hf.bound x hx) (hg.bound x hx)

include h hna ha in
theorem sum {I : Type} (s : Finset I) {u : I → M.Ω → ℂ} (hb : ∀ i, Bound v a M z (u i)) :
    Bound v a M z (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (v:=v) (a:=a) (z:=z) h 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hb i).defined.add ih.defined h, fun x hx => ?_⟩
    rw [(hb i).defined.value_add ih.defined h hx]
    exact Jets.bounded_add hna ha.le ((hb i).bound x hx) (ih.bound x hx)

end Bound
end
end ZilberPink.ArithmeticFrame.JetBound
