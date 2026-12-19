import ZilberPink.ScottStrips
import ZilberPink.FrickeStrips

/-!
# A full ordered set of transition labels for the cut planes
-/

namespace ZilberPink.Scott

open Set Function Energy.Hermitian Energy.Cut
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {P : Finset ℂ} {A : Axis} {k : ℕ} {p : Fin k → ℂ} {h : ℝ}

theorem exists_transitions [PreconnectedSpace Ω] (hd : RightDeck X) (he : X.base = (P : Set ℂ)ᶜ)
    (hp : range p = P) (hm : StrictMono (A.x ∘ p)) (hh : 0 < h)
    (hg : ∀ i j, i ≠ j → h ≤ |A.x (p i) - A.x (p j)|) :
    ∃ (S T : Sheet X) (B : Fin (k+1) → F), S.region = A.safe P 1 ∧ T.region = A.safe P (-1) ∧
      B 0 = 1 ∧ (∀ i z, Strip (A.x ∘ p) i (A.x z) → X.deck (B i) (S.lift z) = T.lift z) ∧
      Subgroup.closure (range B) = ⊤ := by
  have hp' (v : ℂ) (hv : v ∈ P) : v ∈ range p := hp.symm ▸ hv
  have hi : InjOn A.x (P : Set ℂ) := by
    intro u hu v hv e
    obtain ⟨i,rfl⟩ := hp' _ hu
    obtain ⟨j,rfl⟩ := hp' _ hv
    exact congrArg p (hm.injective e)
  choose w hw using strip_sample (A.x ∘ p) hm hg hh
  let u := fun i => A.point (w i) 0
  have hv (i) : u i ∈ A.safe P 1 ∩ A.safe P (-1) := by
    apply (A.regular_iff P _).mpr
    intro t ht
    obtain ⟨j,rfl⟩ := hp' _ ht
    rw [show A.x (u i) = w i from A.x_point _ _]
    exact Strip.ne _ (hw i) j
  obtain ⟨a,ha⟩ := ((P.finite_toSet.image A.y).bddAbove)
  obtain ⟨b,hb⟩ := ((P.finite_toSet.image A.y).bddBelow)
  obtain ⟨q,hq⟩ := X.onto ⟨u 0,he.symm ▸ A.safe_avoids P 1 (hv 0).1⟩
  have hq' : X.z q = u 0 := congrArg Subtype.val hq
  obtain ⟨S,hs,hs'⟩ := A.exists_sheet X he (s := 1) (h := a+1)
    (fun v hv => by linarith [ha (mem_image_of_mem A.y hv)]) (hq'.symm ▸ (hv 0).1)
  obtain ⟨T,ht,ht'⟩ := A.exists_sheet X he (s := -1) (h := b-1)
    (fun v hv => by linarith [hb (mem_image_of_mem A.y hv)]) (hq'.symm ▸ (hv 0).2)
  have hn (i) : ∃ c, X.deck c (S.lift (u i)) = T.lift (u i) :=
    X.transitive _ _ (Subtype.ext ((S.proj _ (hs.symm ▸ (hv i).1)).trans (T.proj _ (ht.symm ▸ (hv i).2)).symm))
  choose B hB using hn
  have hz : B 0 = 1 := by
    apply hd.free (S.lift (u 0))
    dsimp only
    rw [hB,hd.one,← hq',hs',ht']
  have hy (i) (z : ℂ) (hz : Strip (A.x ∘ p) i (A.x z)) :
      X.deck (B i) (S.lift z) = T.lift z := by
    refine A.shift_eq_on_strip hs ht ?_ (hB i)
    rw [show A.x (u i) = w i from A.x_point _ _]
    intro y hy
    obtain ⟨j,rfl⟩ := hp' _ hy
    rcases lt_or_ge j.val i.val with h | h
    · exact .inr ⟨(hw i j).1 h,(hz j).1 h⟩
    exact .inl ⟨(hw i j).2 h,(hz j).2 h⟩
  refine ⟨S,T,B,hs,ht,hz,hy,top_unique ?_⟩
  have hc : X.base ⊆ S.region ∪ T.region := by rw [he,hs,ht]; exact A.safe_covers P hi
  rw [← S.transitions_generate T hd hc (by rw [hs,ht]; exact ⟨_,hv 0⟩)]
  apply Subgroup.closure_mono
  rintro d ⟨z,hz,he⟩
  rw [hs,ht,A.regular_iff] at hz
  obtain ⟨i,hi⟩ := in_strip _ hm (fun j => hz (p j) (show p j ∈ (P : Set ℂ) from hp ▸ mem_range_self j))
  exact ⟨i,hd.free _ ((hy i z hi).trans he.symm)⟩

end
end ZilberPink.Scott
