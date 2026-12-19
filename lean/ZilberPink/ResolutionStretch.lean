import ZilberPink.ResolutionPair

/-!
# Resolving the ratio of a vertical coordinate to a base monomial
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {F G : Filter (Pair d)} {z c : ℂ}

theorem stretch_add (a b : Ex d) : stretch (a+b) = stretch a ∘ stretch b := by
  funext x
  simp only [stretch,comp_apply,mon_add,mul_assoc]

private theorem transport_inverse (i : Fin d) (b : Ex d)
    (h : F ≤ map (stretch (Pi.single i 1)) G) (hg : InverseChart b G z) :
    InverseChart (Pi.single i 1 + b) F 0 := by
  obtain ⟨C,v,hc,hu,hv,h₀,he⟩ := hg
  have hm : stretch (Pi.single i 1) (0,z) = (0,0) := by simp [stretch,mon_single]
  let D := C.comp _ (analytic_stretch _ _) hm h
  have hd (t) : (D.g t).2 = (C.g t).1 i * (C.g t).2 := by
    exact congrArg (· * _) (mon_single _ _)
  refine ⟨D,v,hc,((hc i).mul hu).congr (Eventually.of_forall fun t => (hd t).symm),hv,h₀,?_⟩
  filter_upwards [he] with t ht
  change mon _ (C.g t).1 = (D.g t).2 * v t
  rw [mon_add,mon_single,ht,hd,mul_assoc]

private theorem ratio_charts (F : Ultrafilter (Pair d)) (h : (F : Filter (Pair d)) ≤ 𝓝 (0,0)) (i : Fin d) :
    (∃ z, (F : Filter (Pair d)) ≤ map (stretch (Pi.single i 1)) (𝓝 (0,z))) ∨
      (F : Filter (Pair d)) ≤ map (blow i) (𝓝 (0,0)) := by
  have h₁ : Tendsto Prod.fst (F : Filter (Pair d)) (𝓝 0) := (continuous_fst.tendsto (0,0)).mono_left h
  have h₂ : Tendsto Prod.snd (F : Filter (Pair d)) (𝓝 0) := (continuous_snd.tendsto (0,0)).mono_left h
  rcases ratio_cases F Prod.snd (fun x => x.1 i) with ⟨z,hz,he⟩|⟨hz,he⟩
  · left
    refine ⟨z,le_map_of_section (h₁.prodMk_nhds hz) ?_⟩
    filter_upwards [he] with x hx
    change (x.1,mon (Pi.single i 1) x.1 * (x.2 / x.1 i)) = x
    rw [mon_single,hx]
  right
  have hu : Tendsto (fun x : Pair d => update x.1 i (x.1 i / x.2)) F (𝓝 0) := by
    have hh := (analytic_update i).continuousAt.tendsto.comp (h₁.prodMk_nhds hz)
    simpa only [Prod.fst_zero,Prod.snd_zero,update_zero,comp_def] using hh
  refine le_map_of_section (hu.prodMk_nhds h₂) ?_
  filter_upwards [he] with x hx
  change (update (update x.1 i (x.1 i / x.2)) i (x.2 * update x.1 i (x.1 i / x.2) i),x.2) = x
  rw [update_self,hx,update_idem,update_eq_self]

theorem stretch_cases (a : Ex d) (F : Ultrafilter (Pair d)) (h : (F : Filter (Pair d)) ≤ 𝓝 (0,c)) :
    (∃ z, stretch a (0,z) = (0,c) ∧ (F : Filter (Pair d)) ≤ map (stretch a) (𝓝 (0,z))) ∨
      InverseChart a F c := by
  generalize hn : ∑ i, a i = n
  induction n using Nat.strong_induction_on generalizing a F c with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      have he : stretch (0 : Ex d) = id := funext fun x => by simp [stretch]
      exact .inl ⟨c,by rw [he]; rfl,by rwa [he,map_id]⟩
    by_cases hc : c ≠ 0
    · exact .inr (inverse_unit ha hc h)
    replace hc := not_ne_iff.mp hc
    subst c
    obtain ⟨i,b,rfl,hb⟩ := split_exp ha
    rcases ratio_charts F h i with ⟨z,hz⟩|hz
    swap
    · exact .inr (inverse_blow i b hz)
    obtain ⟨G,hG,he⟩ := lift_ultra hz
    rcases ih _ (hb.trans_eq hn) b G hG rfl with ⟨w,hw,hh⟩|hh
    · left
      refine ⟨w,by simp [stretch,mon_add,mon_single],?_⟩
      rw [stretch_add,← map_map,← he]
      exact map_mono hh
    exact .inr (transport_inverse i b he.ge hh)

end
end ZilberPink.ComplexGerms.Resolution
