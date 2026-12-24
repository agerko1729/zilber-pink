import ZilberPink.CompactCounts.Sheets

/-!
# Common slices with prescribed values of holomorphic functions

Successive Weierstrass remainders express a function on tuples of
monic roots as a polynomial in the roots, with analytic coefficients.
The continuation argument for polynomial equations now preserves the
function's value. It need not preserve membership in the original sheet.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter Set
open scoped Topology
noncomputable section
variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {c : E → Vec m}

omit [FiniteDimensional ℂ E] in
private theorem all_root_tuples (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = 0)
    {P : E × Vec n → Prop} (hP : ∀ᶠ y in 𝓝 0, P y) :
    ∀ᶠ t in 𝓝 0, ∀ x : Vec n, (∀ i, monic (c t) (x i) = 0) → P (t,x) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp hV
  have hb : ∀ᶠ y : E × ℂ in 𝓝 (0,0), ‖y.2‖ < r :=
    continuousAt_snd.norm.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [hU, eventually_all_roots hc h₀ hb] with t ht hy x hx
  exact h ⟨ht,hv (mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr).mpr fun i => hy _ (hx i)))⟩

private def term (x : Vec n) (j : Fin n → Fin m) := ∏ i, x i ^ (j i).val

/-- Weierstrass division in each root variable gives polynomials with
analytic coefficients. All choices of roots near the central fiber work. -/
private theorem tuple_remainder (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = 0)
    {f : E × Vec n → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ b : (Fin n → Fin m) → E → ℂ, (∀ j, AnalyticAt ℂ (b j) 0) ∧
      ∀ᶠ t in 𝓝 0, ∀ x : Vec n, (∀ i, monic (c t) (x i) = 0) →
        f (t,x) = ∑ j, b j t * term x j := by
  induction n with
  | zero =>
    refine ⟨fun _ t => f (t,0),fun _ => hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,
      .of_forall fun t x _ => ?_⟩
    rw [Subsingleton.elim x 0]
    simp [term]
  | succ n ih =>
    let u (y : (E × Vec n) × ℂ) := (y.1.1,(Fin.cons y.2 y.1.2 : Vec (n+1)))
    have hu : AnalyticAt ℂ u 0 := by
      refine (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_pi_iff.mpr ?_)
      refine Fin.cases analyticAt_snd fun i => ?_
      exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i
    have hu₀ : u 0 = 0 := Prod.ext rfl (funext (Fin.cases rfl fun _ => rfl))
    obtain ⟨R,hR,he⟩ := remainder_over (c := c ∘ Prod.fst) (hc.comp_of_eq analyticAt_fst rfl) h₀
      (hf.comp_of_eq hu hu₀)
    choose b hb hb' using fun i => ih (analyticAt_pi_iff.mp hR i)
    refine ⟨fun j => b (j 0) (Fin.tail j),fun _ => hb _ _,?_⟩
    filter_upwards [all_root_tuples hc h₀ he,eventually_all.mpr hb'] with t ht hs x hx
    have htail : ∀ i, monic (c t) (Fin.tail x i) = 0 := fun i => hx i.succ
    have h := ht (Fin.tail x) htail (x 0) (hx 0)
    change f (t,Fin.cons (x 0) (Fin.tail x)) = _ at h
    rw [Fin.cons_self_tail] at h
    rw [h,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i _ htail,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = b i j t * term x (Fin.cons i j)
    rw [show term x (Fin.cons i j) = x 0 ^ i.val * term (Fin.tail x) j from Fin.prod_univ_succ _]
    ring

open MvPolynomial in
private theorem root_equation (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = 0)
    {f : E × Vec n → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (r : ℕ) (b : E → Vec r) (P : MvPolynomial (Fin (r+n)) ℂ), AnalyticAt ℂ b 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : Vec n, (∀ i, monic (c t) (x i) = 0) →
        f (t,x) = eval (Fin.append (b t) x) P := by
  classical
  obtain ⟨a,ha,he⟩ := tuple_remainder hc h₀ hf
  let r := Fintype.card (Fin n → Fin m)
  let e := Fintype.equivFin (Fin n → Fin m)
  let b : E → Vec r := fun t i => a (e.symm i) t
  let P : MvPolynomial (Fin (r+n)) ℂ :=
    ∑ j : Fin n → Fin m, X (Fin.castAdd n (e j)) * ∏ i, X (Fin.natAdd r i) ^ (j i).val
  refine ⟨r,b,P,analyticAt_pi_iff.mpr fun _ => ha _,?_⟩
  filter_upwards [he] with t ht x hx
  rw [ht x hx]
  simp only [P,map_sum,map_mul,map_prod,map_pow,eval_X,Fin.append_left,Fin.append_right,b,Equiv.symm_apply_apply,term]

/-- Any fixed level of finitely many analytic observables can be continued
on common neighborhoods. These neighborhoods are independent of the level. -/
private theorem uniform_root_level {J : Type} [Fintype J] {k d : ℕ} {c : Vec k × Vec d → Vec m}
    (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = 0) {f : J → (Vec k × Vec d) × Vec n → ℂ}
    (hf : ∀ j, AnalyticAt ℂ (f j) 0) {D : Set (Vec n)} (hD : D ∈ 𝓝 0) :
    ∃ A ∈ 𝓝 (0 : Vec k), ∃ U ∈ 𝓝 (0 : Vec d), ∀ a ∈ A, ∀ u ∈ U, ∀ w : J → ℂ,
      (∀ᶠ s in 𝓝 u, ∃ x : Vec n, (∀ i, monic (c (a,s)) (x i) = 0) ∧ ∀ j, f j ((a,s),x) = w j) →
      ∀ v ∈ U, ∃ x ∈ D, ∀ j, f j ((a,v),x) = w j := by
  choose l b P hb he using fun j => root_equation hc h₀ (hf j)
  have hd : ∀ᶠ y : (Vec k × Vec d) × Vec n in 𝓝 0, y.2 ∈ D := continuous_snd.continuousAt.eventually hD
  have ht := (hc.eventually_analyticAt.and (all_root_tuples hc h₀ hd)).and
    (eventually_all.mpr fun j => (hb j).eventually_analyticAt.and (he j))
  obtain ⟨A,hA,V,hV,h⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hV
  let U := Metric.ball (0 : Vec d) r
  refine ⟨A,hA,U,Metric.ball_mem_nhds _ hr,fun a ha u hu w hw v hv => ?_⟩
  have h' (s : Vec d) (ht : s ∈ U) := h (show (a,s) ∈ A ×ˢ V from ⟨ha,hs ht⟩)
  have hc' : AnalyticOnNhd ℂ (fun s => c (a,s)) U :=
    fun s ht => (h' s ht).1.1.comp (analyticAt_const.prod analyticAt_id)
  have hb' (j) : AnalyticOnNhd ℂ (fun s => b j (a,s)) U :=
    fun s ht => ((h' s ht).2 j).1.comp (analyticAt_const.prod analyticAt_id)
  obtain ⟨L,hL,hl⟩ := eventually_iff_exists_mem.mp (hw.and (Metric.isOpen_ball.mem_nhds hu))
  choose y hy heq using fun s : L => (hl s.val s.property).1
  obtain ⟨x,hx,hx'⟩ := continue_monic (convex_ball _ _).isPreconnected hu hL
    (m := fun _ => m) (fun _ => hc') y hy hv
  refine ⟨x,(h' v hv).1.2 x hx,fun j => ?_⟩
  have hcont := hx' _ _ (hb' j) (P j - MvPolynomial.C (w j)) (by
    intro s
    have ht := ((h' s.val (hl _ s.property).2).2 j).2 _ (hy s)
    rw [map_sub,MvPolynomial.eval_C,← ht,heq s j,sub_self])
  rw [map_sub,MvPolynomial.eval_C,sub_eq_zero] at hcont
  exact (((h' v hv).2 j).2 x hx).trans hcont

namespace Sheets
variable {I : Type} {p k : ℕ} {l : Filter I} {a : I → Vec p}
  {x : I → Vec n} {S : Set (Vec p × Vec n)} (T : Sheets l a x S)

/-- Constant analytic observables on the sampled sheets attain the same
values on every sufficiently small common linear slice. The new points
are asserted to lie in the prescribed neighborhood, not on the sheets. -/
theorem common_analytic_slice (hx : Tendsto x l (𝓝 0)) {g : Vec n → Vec k} (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ i in l, ∀ᶠ u in 𝓝 (T.free (x i)), g (T.path i u) = g (x i))
    {D : Set (Vec n)} (hD : D ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : Vec T.d), ∀ᶠ i in l, ∀ v ∈ U, ∃ z ∈ D, T.free z = v ∧ g z = g (x i) := by
  obtain ⟨m,c,_,hc,h₀,hm⟩ := T.monic_coordinates hx
  let J := Fin T.d ⊕ Fin k
  let F (j : J) (y : (Vec T.k × Vec T.d) × Vec n) :=
    Sum.elim (fun e => T.free y.2 e - y.1.2 e) (fun e => g y.2 e) j
  have hf (j : J) : AnalyticAt ℂ (F j) 0 := by
    rcases j with j|j
    · exact ((analyticAt_pi_iff.mp (T.free.analyticAt 0) j).comp_of_eq analyticAt_snd rfl).sub
        (analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) j)
    exact (analyticAt_pi_iff.mp hg j).comp_of_eq analyticAt_snd rfl
  obtain ⟨A,hA,U,hU,hl⟩ := uniform_root_level hc h₀ hf hD
  have ht : Tendsto (T.free ∘ x) l (𝓝 0) := by
    simpa only [map_zero] using (T.free.continuous.tendsto 0).comp hx
  refine ⟨U,hU,?_⟩
  filter_upwards [T.center.eventually hA,ht.eventually hU,T.lift,hm,he] with i ha hu hi hm he v hv
  let w : J → ℂ := Sum.elim (fun _ => 0) (g (x i))
  obtain ⟨z,hz,hzz⟩ := hl _ ha _ hu w (by
    filter_upwards [hm,hi.2.2,he] with t hm hi he
    refine ⟨T.path i t,hm,?_⟩
    rintro (j|j)
    · exact sub_eq_zero.mpr (congrFun hi.1 j)
    exact congrFun he j) v hv
  exact ⟨z,hz,funext fun j => sub_eq_zero.mp (hzz (.inl j)),funext fun j => hzz (.inr j)⟩

theorem analytic_slice (hx : Tendsto x l (𝓝 0)) {g : Vec n → Vec k} (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ i in l, ∀ᶠ u in 𝓝 (T.free (x i)), g (T.path i u) = g (x i))
    {D : Set (Vec n)} (hD : D ∈ 𝓝 0) : ∀ᶠ i in l, ∃ z ∈ D, T.free z = 0 ∧ g z = g (x i) := by
  obtain ⟨U,hU,h⟩ := T.common_analytic_slice hx hg he hD
  exact h.mono fun _ hi => hi 0 (mem_of_mem_nhds hU)

end Sheets

end
end ZilberPink.Coordinates.Weierstrass
