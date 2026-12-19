import ZilberPink.AffineLoopLines
import ZilberPink.AffineLoopKiller
import ZilberPink.AffineLoopConnected
import ZilberPink.AffineLoopValid

/-!
# Adding the ordered rows above the variable point
-/

namespace ZilberPink.PathCover

open Set Function Coordinates RiemannCover.Moments AffineTest
open scoped Topology
noncomputable section

variable {k d n m : ℕ} {I : Type} [Finite I]
    {p : PrimeChart.Pol (k+1)} (L : LineRegion p)
    {Ω : Type} [TopologicalSpace Ω] {π : Ω → PolyRegion p} (hπ : IsCoveringMap π)

theorem LineRegion.extend {S : Set (I → ℂ)} (ht : Test S) (hc : IsPathConnected S)
    (f : Fin k → I) (a : Fin (width n m) → I) (v : C(S,Rows d n ℂ))
    (hl : ¬ IsMeagre ((fun x => x ∘ f) '' S)) (u : C(S,PolyRegion L.q))
    (hu : ∀ s, (u s).val = s.val ∘ f)
    (hg : ∀ s : S, s.val ∘ a ∈ Good d (L.family.P (u s)))
    (hv : ∀ s : S, Presents (s.val ∘ a) L.family.w (v s)) (x : S)
    (hs : ∀ β : Path x x, Returns hπ (Path.Homotopic.Quotient.mk (β.map (L.horizontal.comp u).continuous)))
    (hx : Matches hπ (L.vertical (u x)) (L.family.zero (u x)) ⟨x.val ∘ a,hg x⟩) :
    Nonempty (LoopKiller π) := by
  letI := isPathConnected_iff_pathConnectedSpace.mp hc
  let J := I ⊕ Unit ⊕ (Fin d × Fin n)
  let e : I → J := Sum.inl
  let b : J := Sum.inr (Sum.inl ())
  let w : Fin d → Fin n → J := fun i j => Sum.inr (Sum.inr (i,j))
  let j : Fin (k+1) → J := Fin.cons b (e ∘ f)
  have he (t : J → ℂ) : t ∘ j = Fin.cons (t b) (t ∘ e ∘ f) :=
    funext (Fin.cases rfl (fun _ => rfl))
  let T : Set (J → ℂ) := {t | t ∘ e ∈ S ∧ MvPolynomial.eval (t ∘ j) p ≠ 0 ∧
    Presents (t ∘ e ∘ a) (t b) (fun i k => t (w i k))}
  have hT : Test T := (ht.preimage (fun i => Expression.proj (e i))).inter
    (((Test.zero p).compl.preimage (fun i => Expression.proj (j i))).inter (test_presents (e ∘ a) b w))
  have hlarge : ¬ IsMeagre ((fun t => t ∘ j) '' T) := by
    let U := interior ((fun t => t ∘ f) '' S)
    let W : Set (Vec (k+1)) := {z | Fin.tail z ∈ U ∧ MvPolynomial.eval z p ≠ 0}
    have ho : IsOpen W := (isOpen_interior.preimage (continuous_pi fun i => continuous_apply i.succ)).inter
      (isOpen_ne_fun p.continuous_eval continuous_const)
    obtain ⟨z,hz⟩ := (ht.project f).interior_nonempty hl
    obtain ⟨y,hy,rfl⟩ := interior_subset hz
    have hp := (L.horizontal (u ⟨y,hy⟩)).property
    change MvPolynomial.eval (Fin.cons _ (u ⟨y,hy⟩).val) p ≠ 0 at hp
    rw [hu] at hp
    have hne : W.Nonempty := ⟨Fin.cons L.family.w (y ∘ f),hz,hp⟩
    intro hm
    apply not_isMeagre_of_isOpen ho hne
    apply hm.mono
    rintro z ⟨hz,hp⟩
    obtain ⟨s,hs,hs'⟩ := interior_subset hz
    let y : S := ⟨s,hs⟩
    have hv' : z 0 ∉ L.family.P (u y) := by
      apply (L.mem _ _).mpr
      rw [hu,show y.val ∘ f = Fin.tail z from hs',Fin.cons_self_tail]
      exact hp
    obtain ⟨r,hr⟩ := hg y _ hv'
    let t : J → ℂ := Sum.elim s (Sum.elim (fun _ => z 0) (uncurry r))
    have hj : t ∘ j = z := by
      rw [he,show t ∘ e ∘ f = Fin.tail z from hs']
      exact Fin.cons_self_tail z
    exact ⟨t,⟨hs,by rwa [hj],hr⟩,hj⟩
  let r : C(T,S) := ⟨fun t => ⟨t.val ∘ e,t.property.1⟩,
    by apply Continuous.subtype_mk; exact continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val⟩
  have hr (t : T) : Fin.cons (t.val b) (u (r t)).val = t.val ∘ j := by rw [hu,he]; rfl
  let c : C(T,(L.over u).Total) :=
    ⟨fun t => ⟨(r t,t.val b),(L.mem (u (r t)) _).mpr ((hr t).symm ▸ t.property.2.1)⟩,
      (r.continuous.prodMk ((continuous_apply b).comp continuous_subtype_val)).subtype_mk _⟩
  let A : C(S,Param n m) := ⟨fun t => t.val ∘ a,continuous_pi fun i =>
    (continuous_apply (a i)).comp continuous_subtype_val⟩
  let B : C(T,Rows d n ℂ) := ⟨fun t i k => t.val (w i k),continuous_pi fun i =>
    continuous_pi fun k => (continuous_apply (w i k)).comp continuous_subtype_val⟩
  refine ⟨{ I := J, S := T, f := j, test := hT, lands := fun _ h => h.2.1, large := hlarge, close := ?_ }⟩
  intro t γ τ hτ hτ'
  have hh := L.ordered_returns u A v hg hv hπ x hs hx (γ.map c.continuous) (B ∘ γ)
    (B.continuous.comp γ.continuous) (congrArg B (γ.target.trans γ.source.symm)) (fun t => (γ t).property.2.2)
  exact (returns_iff hπ _).mp hh τ hτ fun s => Subtype.ext ((hτ' s).trans (hr (γ s)).symm)

end
end ZilberPink.PathCover
