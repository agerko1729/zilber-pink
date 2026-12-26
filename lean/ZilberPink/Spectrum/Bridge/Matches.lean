import ZilberPink.Spectrum.Bridge.Recovery

/-!
# Exchanging disjoint pairs of ports

Each pair has two bit positions and its own midpoint.
Different ports may share a position in the plane.
-/

namespace ZilberPink.Spectrum.Phase
noncomputable section
variable {ι I : Type} [DecidableEq ι] [DecidableEq I] (t : I × Option Bool ↪ ι)

def travel (g : ℝ) (e : I) (i : ι) : ℂ :=
  if i = t (e,some true) then g else if i = t (e,some false) then -(g:ℂ) else 0

def moved (x : ι → ℂ) (g : ℝ) (s : Finset I) (i : ι) := x i + ∑ e ∈ s, travel t g e i

variable (x : ι → ℂ) (g : ℝ) (s : Finset I) (e : I)

omit [DecidableEq I] in
theorem moved_free (i : ι) (hi : ∀ e ∈ s, ∀ b : Bool, i ≠ t (e,some b)) :
    moved t x g s i = x i := by
  unfold moved
  rw [Finset.sum_eq_zero (fun j hj => by rw [travel,if_neg (hi j hj true),if_neg (hi j hj false)]),add_zero]

omit [DecidableEq I] in
theorem moved_idle (he : e ∉ s) (b : Option Bool) :
    moved t x g s (t (e,b)) = x (t (e,b)) := by
  refine moved_free t x g s _ fun j hj c h => ?_
  have eq : e = j := congrArg Prod.fst (t.injective h)
  exact he (eq.symm ▸ hj)

omit [DecidableEq I] in
theorem moved_hit (he : e ∈ s) (b : Bool) :
    moved t x g s (t (e,some b)) = x (t (e,some b)) + if b then (g:ℂ) else -(g:ℂ) := by
  unfold moved
  rw [Finset.sum_eq_single_of_mem e he (fun j _ hj => by
    simp only [travel,t.injective.eq_iff,Prod.mk.injEq,hj.symm,false_and,if_false])]
  cases b <;> simp [travel,t.injective.eq_iff]

theorem moved_swap (he : e ∉ s) (hx : x (t (e,some false)) = x (t (e,some true)) + g) :
    moved t x g (insert e s) = moved t x g s ∘ Equiv.swap (t (e,some true)) (t (e,some false)) := by
  funext i
  by_cases hl : i = t (e,some true)
  · subst i
    rw [Function.comp_apply,Equiv.swap_apply_left,moved_idle _ _ _ _ _ he,
      moved_hit _ _ _ _ _ (Finset.mem_insert_self _ _),hx]
    rfl
  by_cases hr : i = t (e,some false)
  · subst i
    rw [Function.comp_apply,Equiv.swap_apply_right,moved_idle _ _ _ _ _ he,
      moved_hit _ _ _ _ _ (Finset.mem_insert_self _ _),hx]
    simp
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hl hr,moved,Finset.sum_insert he,
    travel,hl,hr,if_false,zero_add]

end
end ZilberPink.Spectrum.Phase

/-!
## The cost of exchanging matched bit legs

For §A10 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, induct on a finite set of disjoint triples. Insert
one midpoint bit, move the remaining pairs, then recover at
the new placement. Disjointness preserves the distances and
the bit formats needed by the induction.
-/

namespace ZilberPink.Spectrum.Phase
open NumberField Tensor MeasureTheory Adelic
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (h₂ : TwoWeights K) {g : ℝ} (hg : 0 < g)

def exchangeCost (g τ : ℝ) :=
  (4*g-τ/2)*Real.log 2 + g*Real.log (Real.cosh (τ*Real.log 2/g))

include ht hw hd h₂ hg in
theorem gross_attach (C : Config ℂ) (X : Regular C.leg K) (l r m : C.leg)
    (u : X.val.site l → Fin 2) (v : X.val.site r → Fin 2)
    (hl : dist (C.point l) (C.point m) = g/2) (hr : dist (C.point m) (C.point r) = g/2) :
    gross μ C (attach X.val l r m u v) + 2*g*Real.log 2 ≤ gross μ C X.val + exchangeCost g τ := by
  let Y : Regular C.leg K := ⟨attach X.val l r m u v,attach_nonzero _ _ _ _ _ _ X.property⟩
  have hs := gross_le_of_costs μ C X Y (g*Real.log 2-τ/2*Real.log 2)
    (g*Real.log 2+g*Real.log (Real.cosh (τ*Real.log 2/g))) ht.le h₂.weight
    (fun w z => (arch_attach F hw hd C w X.val l r m u v (g:=g) (by rw [hl,hr]; linarith)
      ht z X.property).trans_eq (by ring))
    (fun w h z => dyadic_attach z ht hw hd C w (h₂.value w h) g hg l r m hl hr X.val u v X.property)
    (fun w h => outside_two C w h X.val l r m u v)
  change gross μ C (attach X.val l r m u v) ≤ _ at hs
  unfold exchangeCost
  linarith only [hs]

variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Nontrivial ι] [DecidableEq I]

omit [NumberField K] [Scaling K] [Fintype ι] [Nontrivial ι] in
theorem card_attach (X : Raw ι K) (l r m : ι) (u : X.site l → Fin 2) (v : X.site r → Fin 2)
    {i : ι} (hi : m ≠ i) :
    Fintype.card ((attach X l r m u v).site i) = Fintype.card (X.site i) := by
  haveI : IsEmpty {j : Unit // m = i} := ⟨fun j => hi j.property⟩
  change Fintype.card (X.site i × ({j : Unit // m = i} → Fin 2)) = _
  simp

omit ht hw hd h₂ in
private theorem half_dist (x y z : ℂ) (hy : y = x + g) (hz : z = x + (g:ℂ)/2) (hp : 0 < g) :
    dist x z = g/2 ∧ dist z y = g/2 := by
  have h₁ : x-z = -(g:ℂ)/2 := by rw [hz]; ring
  have h₂' : z-y = -(g:ℂ)/2 := by rw [hy,hz]; ring
  simp [dist_eq_norm,h₁,h₂',abs_of_pos hp]

include ht hw hd h₂ hg in
theorem matched (hp : ∀ C X, 0 ≤ bridgeSum μ C X)
    (t : I × Option Bool ↪ ι) (x : ι → ℂ)
    (hx : ∀ e, x (t (e,some false)) = x (t (e,some true)) + g)
    (hy : ∀ e, x (t (e,none)) = x (t (e,some true)) + (g:ℂ)/2)
    (s : Finset I) (X : Regular ι K) (hX : ∀ e ∈ s, ∀ b, Fintype.card (X.val.site (t (e,some b))) = 2) :
    2 * F.prices (Config.of (moved t x g s)) (ofRaw X.val) ≤
      gross μ (Config.of x) X.val + (s.card:ℝ) * exchangeCost g τ := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    have he : moved t x g ∅ = x := funext fun i => by simp [moved]
    rw [he,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero,gross_eq μ (Config.of x) X h₂.weight]
    exact le_add_of_nonneg_right (hp _ _)
  | @insert e s he ih =>
    let l := t (e,some true)
    let r := t (e,some false)
    let m := t (e,none)
    have hlr : l ≠ r := by simp [l,r,t.injective.eq_iff]
    obtain ⟨hl,hr⟩ := half_dist _ _ _ (hx e) (hy e) hg
    let u := Fintype.equivFinOfCardEq (hX e (Finset.mem_insert_self _ _) true)
    let v := Fintype.equivFinOfCardEq (hX e (Finset.mem_insert_self _ _) false)
    let Y : Regular ι K := ⟨attach X.val l r m u v,attach_nonzero _ _ _ _ _ _ X.property⟩
    have hY (j : I) (hj : j ∈ s) (b : Bool) : Fintype.card (Y.val.site (t (j,some b))) = 2 := by
      have hm : m ≠ t (j,some b) := by simp [m,t.injective.eq_iff]
      exact (card_attach X.val l r m u v hm).trans (hX j (Finset.mem_insert_of_mem hj) b)
    have hm := ih Y hY
    have hc := gross_attach μ ht hw hd h₂ hg (Config.of x) X l r m u v hl hr
    have hy' : dist (moved t x g s l) (moved t x g s m) + dist (moved t x g s m) (moved t x g s r) ≤ g := by
      simp only [l,r,m,moved_idle t x g s e he,hl,hr]
      linarith
    have hr' := swap_price F hw hd (moved t x g s) X.val l r m u v hlr hy'
    rw [moved_swap t x g s e he (hx e),Finset.card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    change 2 * F.prices (Config.of (moved t x g s ∘ Equiv.swap l r)) (ofRaw X.val) ≤ _
    change 2 * F.prices (Config.of (moved t x g s)) (ofRaw (attach X.val l r m u v)) ≤
      gross μ (Config.of x) (attach X.val l r m u v) + _ at hm
    linarith only [hm,hc,hr']

end
end ZilberPink.Spectrum.Phase
