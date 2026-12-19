import ZilberPink.GramRadiusMonodromy
import ZilberPink.GramRadiusTree
import ZilberPink.GramVolumeShortWord

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover
open scoped ComplexOrder
variable {P : Finset ℂ} {w : punctured P} {D₀ : Disk}

private theorem crossing {n : ℕ} (M : Model P n) [ConnectedSpace M.Ω] [Fintype (M.layer w)]
    (S : Set (Loops w)) (hS : Submonoid.closure S = ⊤) (T : Finset (M.layer w)) (x : M.layer w)
    (hx : x ∈ T) (ht : T ≠ Finset.univ) :
    ∃ y ∈ T, ∃ g ∈ S, M.permutes w g y ∉ T := by
  by_contra! h
  have he (v : List (Loops w)) (hv : ∀ a ∈ v, a ∈ S) : M.permutes w v.prod x ∈ T := by
    induction v with
    | nil => simpa using hx
    | cons a v ih =>
      rw [List.prod_cons,map_mul,Equiv.Perm.mul_apply]
      exact h _ (ih (fun i hi => hv i (List.mem_cons_of_mem _ hi))) a (hv _ (List.mem_cons_self ..))
  apply ht
  apply Finset.eq_univ_of_forall
  intro y
  obtain ⟨v,hv,_,heq⟩ := short_word M S hS x y
  rw [← heq]
  exact he v hv

/-- The degree enters only once in comparing the sum over a
fiber. Adjacent sheets are tested against all positive matrices. -/
theorem fiber_bound (hD : D₀.region ⊆ punctured P) (hw : D₀.center = w.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] [Fintype (M.layer w)]
        (G : Type) [Group G] (D : ArithmeticFrame.Deck M G)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (j : ℕ) (c : ℝ), 0 ≤ c → Control H D₀ j c →
        logdet (H.value x.val + ∑ i : M.layer w, H.value i.val) - logdet (H.value x.val) ≤
          r*Real.log (1+M.S.degree)/2+M.S.degree*((L+128*Real.sqrt (j+1))*Real.sqrt (r*H.total (flat D).base)+2*c) := by
  classical
  obtain ⟨S,hf,hS⟩ := Coordinates.AffineLine.finite_alphabet P w
  obtain ⟨L,hL,h⟩ := word_potential hD hw hf.toFinset
  refine ⟨L,hL,fun n M _ _ G _ D r ρ H hi x j c hc hδ => ?_⟩
  have he : Fintype.card (M.layer w) = M.S.degree := Nat.card_eq_fintype_card.symm.trans (M.S.size w).2
  rw [← he]
  refine sum_bound (fun i : M.layer w => H.value i.val) x _ (fun i => H.pos _) (by positivity) ?_
  intro T hx ht
  obtain ⟨y,hy,g,hg,hz⟩ := crossing M S hS T x hx ht
  refine ⟨y,hy,M.permutes w g y,hz,fun B hB => ?_⟩
  have hv : ∀ a ∈ [g], a ∈ hf.toFinset := by simpa using hg
  have hh := h n M G D r ρ H hi j c hδ [g] hv (transport M.S.cover y)
    (continuous_transport M.S.cover y (isOpen_punctured P)) (transport_proj M.S.cover y) B hB
  simpa only [List.prod_singleton,List.length_singleton,Nat.cast_one,one_mul,transport_point,transport_deck_point,
    M.permutes_apply] using (abs_le.mp hh).2

end
end ZilberPink.GramRadius
