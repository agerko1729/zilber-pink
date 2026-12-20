import ZilberPink.GaugeFamilySeparated

/-!
# Quantitative separation under projection to distinct coordinates
-/

namespace ZilberPink.Separation

open Filter Function MvPolynomial Fuchsian.Infinitesimal.Equations Coordinates
noncomputable section

variable {d n k : ℕ} {i : Fin d → Fin n} {L : Type} [Field L] [NumberField L]

theorem height_rename (hi : Injective i) (p : MvPolynomial (Fin d) L) :
    Height.logHeight (affineTuple (rename i p)) = Height.logHeight (affineTuple p) := by
  let f : ↥p.support → ↥(rename i p).support := fun x =>
    ⟨Finsupp.mapDomain i x.val,by rw [support_rename_of_injective hi];exact Finset.mem_image_of_mem _ x.property⟩
  have hf : Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (Finsupp.mapDomain_injective hi (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,hx⟩
    rw [support_rename_of_injective hi] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨y,hy⟩,rfl⟩
  let e := Equiv.optionCongr (Equiv.ofBijective f hf)
  have he : affineTuple (rename i p) ∘ e = affineTuple p := by
    funext t
    cases t with
    | none => rfl
    | some x => exact coeff_rename_mapDomain _ hi p x.val
  rw [← he,Height.logHeight_comp_equiv]

theorem rename_affineTests (hi : Injective i) {p : MvPolynomial (Fin d) ℂ} (hp : p ∈ affineTests d k) :
    rename i p ∈ affineTests n k := by
  obtain ⟨K,hK,hF,σ,q,hq,hr,hc,rfl⟩ := hp
  letI := hK
  letI := hF
  exact ⟨K,hK,hF,σ,rename i q,(totalDegree_rename_le _ _).trans hq,hr,
    (height_rename hi q).trans_le hc,by rw [map_rename]⟩

theorem SeparatedOn.coordinates {S : Set (Vec n)} {u : Vec n} (hu : SeparatedOn S u)
    (hi : Injective i) : SeparatedOn (parameterClosure (u ∘ i)) (u ∘ i) := by
  obtain ⟨hs,c,hc⟩ := hu
  refine ⟨fun _ _ h => h,c,hc.mono fun k hk p hp => ?_⟩
  rintro ⟨y,hy,he⟩
  have ha : ∀ j, IsAlgebraic ℚ (p.coeff j) := by
    obtain ⟨K,hK,hF,σ,q,_,_,_,rfl⟩ := hp
    letI := hK
    letI := hF
    exact Chow.algebraic_numberField_map σ q
  have hh : eval u (rename i p) ≠ 0 := by
    rw [eval_rename]
    exact fun h => he (hy _ ha h)
  simpa only [eval_rename] using hk _ (rename_affineTests hi hp) ⟨u,hs,hh⟩

end
end ZilberPink.Separation
