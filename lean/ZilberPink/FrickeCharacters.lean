import ZilberPink.FrickeRecursion

/-!
# Five traces determine a two-dimensional character on two generators
-/

namespace ZilberPink.Fricke

variable {K G : Type*} [CommRing K] [Group G] (ρ τ : G →* Mat K) (a b : G)

private def Agree (g : G) :=
  tr ρ g = tr τ g ∧ tr ρ (g*a) = tr τ (g*a) ∧ tr ρ (g*b) = tr τ (g*b) ∧
    tr ρ (g*a*b) = tr τ (g*a*b)

private theorem agree_iff (g) :
    Agree ρ τ a b g ↔ ∀ w ∈ ({1,a,b,a*b} : Set G), tr ρ (g*w) = tr τ (g*w) := by
  simp [Agree,mul_assoc]

variable (ha : tr ρ a = tr τ a) (hb : tr ρ b = tr τ b) (hc : tr ρ (a*b) = tr τ (a*b))
    (hda : (ρ a).det = (τ a).det) (hdb : (ρ b).det = (τ b).det)

include ha hb hc hda hdb in
private theorem step {g u : G} (hg : Agree ρ τ a b g) (hu : u ∈ ({a,b} : Set G)) :
    Agree ρ τ a b (g*u) := by
  obtain ⟨h,h₁,h₂,h₃⟩ := hg
  rcases hu with (rfl | rfl)
  · refine ⟨h₁,?_,h₃,?_⟩
    · rw [repeat_last ρ,repeat_last τ,ha,hda,h₁,h]
    rw [repeat_at ρ,repeat_at τ,ha,hda,h₃,h₂]
  refine ⟨h₂,?_,?_,?_⟩
  · rw [swap_last ρ,swap_last τ,ha,hb,hc,h,h₁,h₂,h₃]
  · rw [repeat_last ρ,repeat_last τ,hb,hdb,h₂,h]
  rw [triple_last ρ,triple_last τ,ha,hc,hdb,h,h₁,h₂]

include ha hb hc hda hdb in
theorem equal_of_determinants (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) :
    ∀ g, tr ρ g = tr τ g := by
  have hs {g u : G} (h : Agree ρ τ a b g) (hu : u ∈ ({a,b} : Set G)) :=
    step ρ τ a b ha hb hc hda hdb h hu
  have h₀ : Agree ρ τ a b 1 := by
    have ho : tr ρ 1 = tr τ 1 := by rw [tr,tr,map_one,map_one]
    simpa only [Agree,one_mul] using And.intro ho ⟨ha,hb,hc⟩
  have he (g : G) (hg : g ∈ Subgroup.closure ({a,b} : Set G)) : Agree ρ τ a b g := by
    refine Subgroup.closure_induction_right (p := fun g _ => Agree ρ τ a b g) h₀
      (fun g _ u hu hh => hs hh hu) ?_ hg
    intro g _ u hu hh
    have hd : (ρ u).det = (τ u).det := hu.elim (fun e => e ▸ hda) (fun e => e ▸ hdb)
    have ht : tr ρ u = tr τ u := hu.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
    apply (agree_iff ρ τ a b _).mpr
    intro w hw
    have hun : IsUnit (ρ u).det := ((Group.isUnit u).map ρ).map Matrix.detMonoidHom
    apply hun.mul_left_cancel
    rw [inverse_at,hd,inverse_at,ht,(agree_iff ρ τ a b g).mp hh w hw,(agree_iff ρ τ a b _).mp (hs hh hu) w hw]
  exact fun g => (he g (hgen.symm ▸ Subgroup.mem_top g)).1

variable [IsDomain K] [CharZero K]

private theorem det_eq {u : G} (h : tr ρ u = tr τ u) (hs : tr ρ (u^2) = tr τ (u^2)) :
    (ρ u).det = (τ u).det := by
  unfold tr at h hs
  rw [pow_two,map_mul,map_mul,trace_square,trace_square,h] at hs
  exact mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0) (sub_right_inj.mp hs)

include ha hb hc in
theorem equal_of_five (haa : tr ρ (a^2) = tr τ (a^2)) (hbb : tr ρ (b^2) = tr τ (b^2))
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) : ∀ g, tr ρ g = tr τ g :=
  equal_of_determinants ρ τ a b ha hb hc (det_eq ρ τ ha haa) (det_eq ρ τ hb hbb) hgen

end ZilberPink.Fricke
