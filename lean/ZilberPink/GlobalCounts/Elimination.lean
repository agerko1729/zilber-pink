import ZilberPink.GlobalCounts.Jets

/-!
# Removing free coordinates at independent depths

A Weierstrass sheet gives an exact expansion of each analytic observable
in bounded weights, parameters and free coordinates. A new depth in a
root of a monic equation forces a new depth in some coefficient. After
normalizing this coefficient, Weierstrass division removes a free
coordinate while preserving exact expansions at the samples.
-/

namespace ZilberPink.Coordinates.Depth
open Filter Set Weierstrass
open scoped Topology
noncomputable section
variable {xI : Type} {p n d : ℕ}

/-- Only the values on the sample need to have this expansion.
It is kept exact at all intermediate steps. -/
structure Expansion (l : Filter xI) (x : xI → Vec n) (a : xI → Vec p) (d : ℕ) where
  N : ℕ
  free : xI → Vec d
  weight : xI → Vec N
  value : Vec N
  ha : Tendsto a l (𝓝 0)
  hx : Tendsto free l (𝓝 0)
  hw : Tendsto weight l (𝓝 value)
  eqn : ∀ (f : Vec n → ℂ), AnalyticAt ℂ f 0 →
    ∃ G : Vec p × Vec d → Vec N, AnalyticAt ℂ G 0 ∧
      ∀ᶠ i in l, f (x i) = ∑ j, weight i j * G (a i,free i) j

namespace Expansion
variable {l : Filter xI} {x : xI → Vec n} {a : xI → Vec p}

theorem sheets {S : Set (Vec p × Vec n)} (T : Sheets l a x S) (hx : Tendsto x l (𝓝 0)) :
    Nonempty (Expansion l x (T.param ∘ a) T.d) := by
  refine ⟨⟨T.N,T.free ∘ x,T.weight ∘ x,T.weight 0,T.center,?_,(T.cont.tendsto 0).comp hx,?_⟩⟩
  · simpa using (T.free.continuous.tendsto 0).comp hx
  intro f hf
  obtain ⟨g,hg,he⟩ := T.expand (f ∘ Prod.snd) (hf.comp_of_eq analyticAt_snd rfl)
  refine ⟨g,hg,?_⟩
  filter_upwards [T.lift,he] with i hi h
  simpa only [hi.2.1,Function.comp_apply] using h.self_of_nhds

def under (T : Expansion l x a d) {k : ℕ} {y : xI → Vec k} {π : Vec k → Vec p}
    (hy : Tendsto y l (𝓝 0)) (hπ : AnalyticAt ℂ π 0) (h₀ : π 0 = 0) (he : ∀ i, π (y i) = a i) :
    Expansion l x y d where
  N := T.N
  free := T.free
  weight := T.weight
  value := T.value
  ha := hy
  hx := T.hx
  hw := T.hw
  eqn f hf := by
    obtain ⟨g,hg,h⟩ := T.eqn f hf
    refine ⟨fun z => g (π z.1,z.2),hg.comp_of_eq ((hπ.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd)
      (by simp [h₀]),?_⟩
    simpa only [he] using h

/-- A nonzero central relation removes a free variable. Other parameters
can already contain values much smaller than any interpolation precision. -/
theorem reduce (T : Expansion l x a (d+1)) {g : Vec p × Vec (d+1) → ℂ}
    (hg : AnalyticAt ℂ g 0) (hn : ¬ ∀ᶠ t in 𝓝 0, g (0,t) = 0)
    (he : ∀ᶠ i in l, g (a i,T.free i) = 0) : Nonempty (Expansion l x a d) := by
  obtain ⟨e,m,c,hc,hc₀,hroot⟩ := prepare_axis hg hn
  let u i := (e.symm (T.free i)).1
  let z i := (e.symm (T.free i)).2
  let t i := ((a i,u i),z i)
  have hu' : Tendsto (e.symm ∘ T.free) l (𝓝 (0,0)) := by
    simpa only [map_zero,Prod.mk_zero_zero] using (e.symm.continuous.tendsto 0).comp T.hx
  have hu : Tendsto u l (𝓝 0) := (continuous_fst.tendsto _).comp hu'
  have hz : Tendsto z l (𝓝 0) := (continuous_snd.tendsto _).comp hu'
  have ht : Tendsto t l (𝓝 0) := (T.ha.prodMk_nhds hu).prodMk_nhds hz
  have haxis (i) : scaleAxis e (t i) = (a i,T.free i) := congrArg (Prod.mk (a i)) (e.apply_symm_apply _)
  have hr : ∀ᶠ i in l, monic (c (a i,u i)) (z i) = 0 := by
    filter_upwards [ht.eventually hroot, he] with i hi he
    exact hi.mp (haxis i ▸ he)
  let B (v : Vec T.N × ℂ) (j : Fin (T.N*m)) :=
    v.1 (finProdFinEquiv.symm j).1 * v.2 ^ (finProdFinEquiv.symm j).2.val
  have hB : Continuous B := continuous_pi fun j =>
    ((continuous_apply _).comp continuous_fst).mul (continuous_snd.pow _)
  refine ⟨⟨T.N*m,u,fun i => B (T.weight i,z i),B (T.value,0),T.ha,hu,
    (hB.tendsto _).comp (T.hw.prodMk_nhds hz),?_⟩⟩
  intro f hf
  obtain ⟨G,hG,hf'⟩ := T.eqn f hf
  choose R hR hR' using fun j => remainder_over hc hc₀ (analytic_axis (analyticAt_pi_iff.mp hG j) e)
  refine ⟨fun y j => R (finProdFinEquiv.symm j).1 y (finProdFinEquiv.symm j).2,
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (hR _) _,?_⟩
  filter_upwards [hf',hr,(T.ha.prodMk_nhds hu).eventually (eventually_all.mpr hR')] with i hi hr he
  have hh j : G (a i,T.free i) j = lower (R j (a i,u i)) (z i) := by
    rw [← haxis]
    exact he j _ hr
  rw [hi,← Equiv.sum_comp finProdFinEquiv (fun j => B (T.weight i,z i) j * _), Fintype.sum_prod_type]
  simp only [B,Equiv.symm_apply_apply,hh,lower,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open private Weierstrass.Sheets.prepare_powers from ZilberPink.CompactCounts.Sheets

/-- Powers of any one observable obey a monic relation at the samples.
Finitely many weights suffice for all powers. -/
theorem roots (T : Expansion l x a d) {f : Vec n → ℂ} (hf : AnalyticAt ℂ f 0)
    (h₀ : Tendsto (f ∘ x) l (𝓝 0)) :
    ∃ (m : ℕ) (c : Fin m → Vec p × Vec d → ℂ), (∀ j, AnalyticAt ℂ (c j) 0) ∧
      ∀ᶠ i in l, (∃ j, c j (a i,T.free i) ≠ 0) ∧
        ∑ j, c j (a i,T.free i) * (f (x i))^j.val = 0 := by
  choose g hg he using fun j : ℕ => T.eqn (fun y => f y^(j+1)) (hf.pow _)
  obtain ⟨V,hV,v,h⟩ := FinitelySpanned.of_analytic
    (g := fun r j y => g r y j) (fun r j => analyticAt_pi_iff.mp (hg r) j)
  letI := hV
  obtain ⟨D,hD⟩ := Finite.exists_le v
  let M := D+1
  obtain ⟨b,hb,hh⟩ := h M
  obtain ⟨m,c,_,hc,_,heq⟩ := Weierstrass.Sheets.prepare_powers v D hD b hb
  let C (j : Fin (m+1)) (z : Vec p × Vec d) := (Fin.snoc (c z) 1 : Vec (m+1)) j
  have hC j : AnalyticAt ℂ (C j) 0 := by
    induction j using Fin.lastCases with
    | last => simp only [C,Fin.snoc_last]; exact analyticAt_const
    | cast j => simpa only [C,Fin.snoc_castSucc] using analyticAt_pi_iff.mp hc j
  refine ⟨m+1,C,hC,?_⟩
  let y i := (a i,T.free i)
  have hy : Tendsto y l (𝓝 0) := T.ha.prodMk_nhds T.hx
  filter_upwards [he M,eventually_all.mpr (fun t => he (v t)),
    hy.eventually (eventually_all.mpr hh),(hy.prodMk_nhds h₀).eventually heq] with i hM hv hr heq
  refine ⟨⟨Fin.last m,by simp [C]⟩,?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [C,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,one_mul]
  apply heq
  change f (x i) ^ (M+1) = ∑ t, b t (y i) * f (x i) ^ (v t + 1)
  dsimp only [y] at hr ⊢
  simp only [hM,hv,hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Expansion

open private tendsto_append from ZilberPink.CompactCounts.Parametrization

variable {I A : Type} {s : Sample I A} {h k : ℕ}
  (P : Scales s h) {x : I → Vec n} {b : I → Vec p}

theorem Scales.append {c : I → Vec k} (hb : P.Carries b) (hc : P.Carries c) :
    P.Carries (fun i => Fin.append (b i) (c i)) := by
  intro j
  induction j using Fin.addCases with
  | left j => simpa only [Fin.append_left] using hb j
  | right j => simpa only [Fin.append_right] using hc j

/-- If a new depth occurs, some coefficient of a monic equation must
carry depth outside the span of the earlier ones. -/
private theorem new_scale (T : Expansion s.L x b d) (hx : Tendsto x s.L (𝓝 0))
    (hb : P.Carries b) {f : Vec n → ℂ} (hf : AnalyticAt ℂ f 0) (hn : s.val (f ∘ x) ∉ P.space) :
    ∃ (k : ℕ) (c : I → Vec k) (g : Vec k × Vec d → ℂ), Tendsto c s.L (𝓝 0) ∧ P.Carries c ∧
      AnalyticAt ℂ g 0 ∧ (¬ ∀ᶠ u in 𝓝 0, g (0,u) = 0) ∧
      s.val (fun i => g (c i,T.free i)) ∉ P.space := by
  have ht : Tendsto (f ∘ x) s.L (𝓝 (f 0)) := hf.continuousAt.tendsto.comp hx
  rw [(s.val_bounded (fun he => hn (he.symm ▸ P.space.zero_mem)) ht).2] at ht
  obtain ⟨m,q,hq,hr⟩ := T.roots hf ht
  obtain ⟨j,hj⟩ := s.polynomial P.space hn (c := fun j i => q j (b i,T.free i)) hr
  exact P.normalize T.ha T.hx hb (hq j) hj

private theorem eliminate_one (T : Expansion s.L x b d) (hx : Tendsto x s.L (𝓝 0))
    (hb : P.Carries b) {f : Vec n → ℂ} (hf : AnalyticAt ℂ f 0) (hn : s.val (f ∘ x) ∉ P.space) :
    ∃ (q e : ℕ) (a : I → Vec q) (Q : Scales s (h+1)),
      e+1 = d ∧ Nonempty (Expansion s.L x a e) ∧ Q.Carries a := by
  obtain ⟨k,c,g,hc,hP,hg,hg₀,hy⟩ := new_scale P T hx hb hf hn
  let y i := g (c i,T.free i)
  have hval : Tendsto y s.L (𝓝 (g 0)) := hg.continuousAt.tendsto.comp (hc.prodMk_nhds T.hx)
  have hzero : g 0 = 0 := (s.val_bounded (fun he => hy (he.symm ▸ P.space.zero_mem)) hval).2
  rw [hzero] at hval
  cases d with
  | zero => exact (hg₀ (.of_forall fun z => by rw [Subsingleton.elim z 0]; exact hzero)).elim
  | succ d =>
    obtain ⟨Q,hQ,he⟩ := P.adjoin hy
    let z i : Vec 1 := fun _ => y i
    let u i := Fin.append (b i) (Fin.append (c i) (z i))
    have hz : Tendsto z s.L (𝓝 0) := tendsto_pi_nhds.mpr fun _ => hval
    have hu : Tendsto u s.L (𝓝 0) := tendsto_append T.ha (tendsto_append hc hz)
    have hh {j : ℕ} {v : I → Vec j} (hv : P.Carries v) : Q.Carries v := by
      intro i
      obtain ⟨ν,hν⟩ := hv i
      exact he _ _ hν
    have hQu : Q.Carries u := Q.append (hh hb) (Q.append (hh hP) (fun _ => hQ))
    let J := p+(k+1)
    let π : Vec J → Vec p := fun v j => v (Fin.castAdd (k+1) j)
    let τ : Vec J → Vec k := fun v j => v (Fin.natAdd p (Fin.castAdd 1 j))
    let a₀ : Fin J := Fin.natAdd p (Fin.natAdd k (0 : Fin 1))
    have hπ : AnalyticAt ℂ π 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp analyticAt_id _
    have hτ : AnalyticAt ℂ τ 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp analyticAt_id _
    have hπ' i : π (u i) = b i := funext fun _ => Fin.append_left ..
    have hτ' i : τ (u i) = c i := by ext; simp only [τ,u,Fin.append_right,Fin.append_left]
    have hz' i : u i a₀ = y i := by simp only [u,a₀,Fin.append_right,z]
    let E := T.under hu hπ rfl hπ'
    let G := fun v : Vec J × Vec (d+1) => g (τ v.1,v.2) - v.1 a₀
    have hG : AnalyticAt ℂ G 0 :=
      (hg.comp_of_eq ((hτ.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl).sub
        (analyticAt_pi_iff.mp analyticAt_fst a₀)
    have hn : ¬ ∀ᶠ v in 𝓝 0, G (0,v) = 0 := by
      simpa only [G,show τ 0 = 0 from rfl,Pi.zero_apply,sub_zero] using hg₀
    refine ⟨_,d,u,Q,rfl,E.reduce hG hn ?_,hQu⟩
    exact .of_forall fun i => by
      change g (τ (u i),T.free i) - u i a₀ = 0
      rw [hτ',hz',sub_self]

/-- Eliminate one free coordinate for each independent depth. The new
parameters are products of monomials in the scales and common factors. -/
theorem eliminate {q : ℕ} {y : A → Vec p} {t : Vec n → Vec k} (hx : Tendsto x s.L (𝓝 0))
    (ht : AnalyticAt ℂ t 0) (T : Expansion s.L x (y ∘ s.a) d)
    (hi : LinearIndependent ℚ (fun j => s.val (fun i => t (x i) j))) (hq : q ≤ k) :
    ∃ (p' d' : ℕ) (a : I → Vec p') (Q : Scales s q),
      d'+q = d ∧ Nonempty (Expansion s.L x a d') ∧ Q.Carries a := by
  induction q with
  | zero =>
    let P : Scales s 0 := ⟨fun _ => Fin.elim0,linearIndependent_empty_type⟩
    exact ⟨p,d,y ∘ s.a,P,rfl,⟨T⟩,fun j => ⟨0,P.common (fun x => y x j)⟩⟩
  | succ q ih =>
    obtain ⟨u,e,b,P,he,⟨E⟩,hP⟩ := ih (by omega)
    obtain ⟨j,hj⟩ := P.outside (t := t ∘ x) hi (by omega)
    obtain ⟨m,N,c,Q,hN,hE,hQ⟩ := eliminate_one P E hx hP (analyticAt_pi_iff.mp ht j) hj
    exact ⟨m,N,c,Q,by omega,hE,hQ⟩

end
end ZilberPink.Coordinates.Depth
