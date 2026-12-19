import ZilberPink.MixedCuspComplement

/-! # Deligne summands split the double graded pieces -/

namespace ZilberPink.MixedFiltrations

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (D : MixedFiltrations K E)
    {j p : ℤ} {x : E}

theorem piece_prev (hx : x ∈ D.piece j p) (hw : x ∈ D.W (j-1)) : x = 0 := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx.2
  have ht : u ∈ D.W (j-1) := by
    rw [← he] at hw
    simpa only [add_sub_cancel_right] using (D.W (j-1)).sub_mem hw (D.tail_le _ _ hv)
  have hg : u ∈ D.back (j-1) p := ⟨ht,D.decG (by omega) hu.2⟩
  have hh : x ∈ D.front (j-1) p ⊓ D.tail (j-1) p :=
    ⟨⟨hw,hx.1.2⟩,he ▸ (D.tail _ _).add_mem (D.back_le le_rfl _ hg) hv⟩
  rw [D.front_inf_tail] at hh
  exact hh

theorem piece_zero (hx : x ∈ D.piece j p) (hs : x ∈ D.front j (p+1) ⊔ D.W (j-1)) : x = 0 := by
  apply D.piece_prev hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hs
  have ht : x ∈ D.back j (p+1) ⊔ D.W (j-1) :=
    sup_le_sup_left (D.tail_le _ _) _ hx.2
  have hh := (D.back j (p+1) ⊔ D.W (j-1)).sub_mem ht (Submodule.mem_sup_right hv)
  rw [← he,add_sub_cancel_right] at hh
  exact he ▸ (D.W _).add_mem (D.opposed _ _ ⟨hu,hh⟩) hv

theorem front_split (j p : ℤ) : D.front j p ≤ D.piece j p ⊔ D.front j (p+1) ⊔ D.front (j-1) p := by
  intro x hx
  have hs : x ∈ D.front j (p+1) ⊔ D.tail j (p+1) := (D.front_sup_tail _ _).symm ▸ hx.1
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hs
  have hv' : v ∈ D.front j p := by
    have hh := (D.front j p).sub_mem hx ⟨hu.1,D.decF (by omega) hu.2⟩
    rwa [← he,add_sub_cancel_left] at hh
  rw [D.tail_eq] at hv
  obtain ⟨s,hs,t,ht,he'⟩ := Submodule.mem_sup.mp hv
  have hh : t ∈ D.front (j-1) p ⊔ D.tail (j-1) p := (D.front_sup_tail _ _).symm ▸ D.tail_le _ _ ht
  obtain ⟨a,ha,b,hb,he''⟩ := Submodule.mem_sup.mp hh
  have hc : v-a ∈ D.piece j p := by
    refine ⟨(D.front _ _).sub_mem hv' ⟨D.inc (by omega) ha.1,ha.2⟩,?_⟩
    exact Submodule.mem_sup.mpr ⟨s,hs,b,hb,by rw [← he',← he''];abel⟩
  exact Submodule.mem_sup.mpr ⟨v-a+u,Submodule.mem_sup.mpr ⟨v-a,hc,u,hu,rfl⟩,a,ha,by rw [← he];abel⟩

end ZilberPink.MixedFiltrations
