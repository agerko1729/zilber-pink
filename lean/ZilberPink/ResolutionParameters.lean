import ZilberPink.ResolutionDifference

/-!
# Separating free parameters from coordinate divisors
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section


variable {n : ℕ} {x : Vec n} {F : Ultrafilter (Vec n)}

theorem split_parameters (a : Ex n) :
    ∃ (d k : ℕ) (c : Vec d × Vec k → Vec n), AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      𝓝 0 ≤ map c (𝓝 0) ∧ ∀ t, (∀ i, a i ≠ 0 → c t i ≠ 0) ↔ ∀ i, t.2 i ≠ 0 := by
  classical
  let I := {i // a i = 0}
  let J := {i // a i ≠ 0}
  let d := Fintype.card I
  let k := Fintype.card J
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let c := fun (t : Vec d × Vec k) i => if hi : a i = 0 then t.1 (e ⟨i,hi⟩) else t.2 (f ⟨i,hi⟩)
  let r : Vec n → Vec d × Vec k := fun t => (fun i => t (e.symm i).val, fun j => t (f.symm j).val)
  have hr : Continuous r := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  have he (t : Vec n) : c (r t) = t := by
    funext i
    by_cases hi : a i = 0 <;> simp [c,hi,r]
  have hc : AnalyticAt ℂ c 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    by_cases hi : a i = 0
    · simp only [dif_pos hi]
      exact analyticAt_pi_iff.mp analyticAt_fst _
    simp only [dif_neg hi]
    exact analyticAt_pi_iff.mp analyticAt_snd _
  refine ⟨d,k,c,hc,funext fun i => by simp [c],le_map_of_section (hr.tendsto 0) (.of_forall he),fun t => ?_⟩
  constructor
  · intro h j
    obtain ⟨⟨i,hi⟩,rfl⟩ := f.surjective j
    simpa only [c,dif_neg hi] using h i hi
  intro h i hi
  simpa only [c,dif_neg hi] using h (f ⟨i,hi⟩)

theorem exists_divisor_lift (hF : (F : Filter (Vec n)) ≤ 𝓝 x)
    {S T : Set (Vec n)} (hs : ZerosAt S x) (ht : ZerosAt T x)
    (hm : ∀ᶠ y in (F : Filter (Vec n)), y ∈ S \ T) :
    ∃ (d k : ℕ) (g : Vec d × Vec k → Vec n), AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (F : Filter (Vec n)) ≤ map g (𝓝 0) ∧
      ∀ᶠ t in 𝓝 0, g t ∈ S \ T ↔ ∀ i, t.2 i ≠ 0 := by
  obtain ⟨l,g,a,_,hg,h₀,hl,he⟩ := exists_difference_lift hF hs ht hm
  obtain ⟨d,k,c,hc,hc',hh,hdiv⟩ := split_parameters a
  refine ⟨d,k,g ∘ c,hg.comp_of_eq hc hc',(congrArg g hc').trans h₀,?_,?_⟩
  · rw [← map_map]
    exact hl.trans (map_mono hh)
  have h : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [hc'] using hc.continuousAt.tendsto
  exact (h.eventually he).mono fun t ht => ht.trans (hdiv t)


end
end ZilberPink.ComplexGerms.Resolution
