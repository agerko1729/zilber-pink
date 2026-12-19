import ZilberPink.AffineLoopLines
import ZilberPink.AffineLoopValid
import ZilberPink.AffineLoopConnected
import ZilberPink.AffineLoopKiller

/-!
# Selecting a family with one matching vertical fiber

The matching condition need not be algebraic. Countably many formats
suffice, and each format lies in a finite union of path-connected
constructible pieces. A large projection selects a piece which
contains at least one matching tuple.
-/

namespace ZilberPink.PathCover

open Set Function Coordinates RiemannCover.Moments AffineTest
noncomputable section

variable {k : ℕ} {p : PrimeChart.Pol (k+1)} (L : LineRegion p)
    {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {π : Ω → PolyRegion p} (hπ : IsCoveringMap π)
    (H : LoopKiller (Restriction.proj (π := π) L.embedding_horizontal))

theorem LineRegion.select (hfin : ∀ y, (π ⁻¹' {y}).Finite) :
    ∃ (d n m : ℕ) (T : Set (Slots H.I d n m → ℂ)),
      T ⊆ Slots.locus p H.S H.f L.family.w d n m ∧ Test T ∧ IsPathConnected T ∧
      ¬ IsMeagre ((fun x => x ∘ Slots.prev ∘ H.f) '' T) ∧
      ∃ (x : H.S) (a : Base d n m (L.family.P (H.proj x))) (v : Rows d n ℂ),
        Matches hπ (L.vertical (H.proj x)) (L.family.zero (H.proj x)) a ∧
        Slots.data x.val a.val L.family.w v ∈ T := by
  let S := Slots.locus p H.S H.f L.family.w
  let V := fun d n m => {z : Slots H.I d n m → ℂ |
    ∃ (x : H.S) (a : Base d n m (L.family.P (H.proj x))) (v : Rows d n ℂ),
      Matches hπ (L.vertical (H.proj x)) (L.family.zero (H.proj x)) a ∧
      Presents a.val L.family.w v ∧ Slots.data x.val a.val L.family.w v = z}
  let f := fun (d n m : ℕ) (x : Slots H.I d n m → ℂ) => x ∘ Slots.prev ∘ H.f
  have hV (d n m) : V d n m ⊆ S d n m := by
    rintro _ ⟨x,a,v,_,hv,rfl⟩
    exact ⟨x.property,fun t ht => a.property t ((L.mem _ t).mpr ht),rfl,hv⟩
  obtain ⟨d,n,m,hn⟩ : ∃ d n m, ¬ IsMeagre (f d n m '' V d n m) := by
    by_contra! hh
    apply H.large
    apply (isMeagre_iUnion fun d => isMeagre_iUnion fun n => isMeagre_iUnion (hh d n)).mono
    rintro _ ⟨x,hx,rfl⟩
    let b := H.proj ⟨x,hx⟩
    obtain ⟨d,n,m,a,ha⟩ := exists_match hπ (L.vertical b) (L.family.zero b) hfin (L.embedding_vertical b)
    obtain ⟨v,hv⟩ := a.property _ (L.family.avoids b)
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨n,mem_iUnion.mpr
      ⟨m,Slots.data x a.val L.family.w v,⟨⟨x,hx⟩,a,v,ha,hv,rfl⟩,rfl⟩⟩⟩
  obtain ⟨T,hT,ht,hp,hl,z,hz,x,a,v,hm,_,he⟩ :=
    (Slots.test_locus p H.test H.f L.family.w).exists_connected (hV d n m) (f d n m) hn
  exact ⟨d,n,m,T,hT,ht,hp,hl,x,a,v,hm,he.symm ▸ hz⟩

end
end ZilberPink.PathCover
