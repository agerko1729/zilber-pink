import ZilberPink.AAISheets
import ZilberPink.TraceEvidenceExact

/-!
# Descent of infinitesimal solutions along ordinary finite coverings
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

theorem solves_average {m : ℕ} (hm : 0 < m) {f : Fin m → ℂ → Mat r} {t : ℂ}
    (h : ∀ i, SolvesAt A B (f i) t) :
    SolvesAt A B (fun z => (m:ℂ)⁻¹ • ∑ i, f i z) t := by
  apply ((HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => h i).const_smul (m:ℂ)⁻¹).congr_deriv
  have hz : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    Finset.sum_const,Finset.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_add,smul_sub,inv_smul_smul₀ hz,
    mul_smul_comm,smul_mul_assoc]

private def back (x : punctured P) (t : ℂ) : punctured P := if h : t ∉ P then ⟨t,h⟩ else x

private theorem back_eq (x : punctured P) {t : ℂ} (ht : t ∉ P) : back x t = ⟨t,ht⟩ := dif_pos ht

private theorem back_cont (x : punctured P) {t : ℂ} (ht : t ∉ P) : ContinuousAt (back x) t := by
  apply tendsto_subtype_rng.mpr
  have he : (fun z => (back x z).val) =ᶠ[𝓝 t] id :=
    ((isOpen_punctured P).eventually_mem ht).mono fun _ h => congrArg Subtype.val (back_eq x h)
  exact continuousAt_id.congr_of_eventuallyEq he

variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured P}

theorem descent (hp : IsCoveringMap p) (x : punctured P)
    (hf : (p ⁻¹' {x}).Finite) (hne : (p ⁻¹' {x}).Nonempty) (G : ℂ → Y → Mat r)
    (hg : ∀ (t : ℂ) (s : ℂ → Y), (∀ᶠ z in 𝓝 t, ContinuousAt s z ∧ (p (s z)).val = z) →
      SolvesAt A B (fun z => G z (s z)) t) : ∃ F, Solution P A B F := by
  classical
  letI := pathConnected_punctured P
  obtain ⟨m,⟨e⟩⟩ := DirectImage.exists_sheets hp x hf
  have hm : 0 < m := Fin.pos ((e x).order x |>.symm ⟨hne.choose,hne.choose_spec⟩)
  let g := fun y i z => ((e y).order (back x z) i).val
  let F := fun y z => (m:ℂ)⁻¹ • ∑ i, G z (g y i z)
  have he (y : punctured P) : F x = F y := by
    funext z
    let b := (e x).order (back x z)
    let c := (e y).order (back x z)
    have hh := (b.trans c.symm).sum_comp (fun i => G z (c i).val)
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hh
    exact congrArg ((m:ℂ)⁻¹ • ·) hh
  refine ⟨F x,fun t ht => ?_⟩
  let y : punctured P := ⟨t,ht⟩
  rw [he y]
  apply solves_average hm
  intro i
  apply hg
  have hu : ∀ᶠ z in 𝓝 t, back x z ∈ (e y).U :=
    (back_cont x ht).eventually ((e y).isOpen.eventually_mem ((back_eq x ht).symm ▸ (e y).mem))
  filter_upwards [hu,(isOpen_punctured P).eventually_mem ht] with z hz hn
  have hs := ((e y).cont i).continuousAt ((e y).isOpen.mem_nhds hz)
  refine ⟨hs.comp_of_eq (back_cont x hn) rfl,?_⟩
  exact congrArg Subtype.val (((e y).order (back x z) i).property.trans (back_eq x hn))

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
