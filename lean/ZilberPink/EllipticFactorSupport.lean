import ZilberPink.CorrespondencePointLie

/-!
# Dimension by independent coordinates in a subspace closed under intersections of supports
-/

namespace ZilberPink.Legendre.Factors

open Set Function Module
noncomputable section

variable {I : Type} (W : Submodule ℂ (I → ℂ))

def Intersects : Prop :=
  ∀ v ∈ W, ∀ w ∈ W, ∃ u ∈ W, ∀ i, u i ≠ 0 ↔ v i ≠ 0 ∧ w i ≠ 0

variable {W}

theorem Intersects.separate (h : Intersects W) {i : I} (hi : ∃ v ∈ W, v i ≠ 0)
    (s : Finset I) (hs : ∀ j ∈ s, ∃ v ∈ W, v i ≠ 0 ∧ v j = 0) :
    ∃ v ∈ W, v i ≠ 0 ∧ ∀ j ∈ s, v j = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hi
  | @insert j s _ ih =>
    obtain ⟨v,hv,hvi,hvs⟩ := ih (fun k hk => hs _ (Finset.mem_insert_of_mem hk))
    obtain ⟨w,hw,hwi,hwj⟩ := hs j (Finset.mem_insert_self ..)
    obtain ⟨u,hu,he⟩ := h v hv w hw
    refine ⟨u,hu,(he i).mpr ⟨hvi,hwi⟩,?_⟩
    intro k hk
    by_contra hn
    obtain ⟨hkv,hkw⟩ := (he k).mp hn
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hkw hwj
    exact hkv (hvs _ hk)

theorem Intersects.surjective {J : Type} [Fintype J] (h : Intersects W) (f : J → I)
    (ha : ∀ i, ∃ v ∈ W, v (f i) ≠ 0)
    (hd : ∀ i j, i ≠ j → ∃ v ∈ W, v (f i) ≠ 0 ∧ v (f j) = 0) :
    Surjective (fun v : W => v.val ∘ f) := by
  classical
  have hx (i : J) : ∃ v ∈ W, v (f i) ≠ 0 ∧ ∀ j, j ≠ i → v (f j) = 0 := by
    let S := (Finset.univ.erase i).image f
    obtain ⟨v,hv,hvi,he⟩ := h.separate (ha i) S (by
      rintro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact hd i k (Finset.mem_erase.mp hk).1.symm)
    exact ⟨v,hv,hvi,fun j hj => he _ (Finset.mem_image.mpr ⟨j,by simp [hj],rfl⟩)⟩
  choose v hv hi he using hx
  intro y
  let w := ∑ i, (y i / v i (f i)) • v i
  refine ⟨⟨w,W.sum_mem (fun i _ => W.smul_mem _ (hv i))⟩,?_⟩
  funext j
  change w (f j) = y j
  simp only [w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · exact div_mul_cancel₀ _ (hi j)
  · exact fun i _ h => by rw [he i j h.symm,mul_zero]
  simp

theorem Intersects.finrank [Finite I] {K : Type} (h : Intersects W) (A : Set I) (cl : I → K)
    (ha : ∀ i, i ∈ A ↔ ∃ v ∈ W, v i ≠ 0)
    (he : ∀ i ∈ A, ∀ j ∈ A, cl i = cl j ↔ ∀ v ∈ W, v i = 0 → v j = 0) :
    Module.finrank ℂ W = (cl '' A).ncard := by
  classical
  let C := cl '' A
  letI : Fintype C := (A.toFinite.image cl).fintype
  choose f hf hc using (show ∀ i : C, ∃ j ∈ A, cl j = i.val from fun i => i.property)
  let L : W →ₗ[ℂ] (C → ℂ) :=
    { toFun := fun v => v.val ∘ f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Injective L := LinearMap.ker_eq_bot.mp (bot_unique (by
    intro v hv
    apply Subtype.ext
    funext j
    change v.val j = 0
    by_contra hn
    have hj := (ha j).mpr ⟨v.val,v.property,hn⟩
    let i : C := ⟨cl j,mem_image_of_mem cl hj⟩
    have hu : v.val (f i) = 0 := congrFun (show L v = 0 from hv) i
    exact hn ((he _ (hf i) _ hj).mp (hc i) _ v.property hu)))
  have hs : Surjective L := by
    apply h.surjective f (fun i => (ha _).mp (hf i))
    intro i j hn
    have hk : cl (f j) ≠ cl (f i) := by rw [hc,hc]; exact fun e => hn (Subtype.ext e.symm)
    have hu := mt (he _ (hf j) _ (hf i)).mpr hk
    push Not at hu
    obtain ⟨v,hv,hj,hi'⟩ := hu
    exact ⟨v,hv,hi',hj⟩
  rw [(LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq,finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

end
end ZilberPink.Legendre.Factors
