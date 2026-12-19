import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Measurable enumeration of full finite fibers

Order the sheets by a Borel injection into the reals. The projection from
the Borel space of sorted sheets is injective, so has a measurable inverse
on its image by the Lusin–Souslin theorem.
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover
open MeasureTheory
noncomputable section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] {d : ℕ}

theorem exists_borel_table (R : α × (Fin d → β) → Prop) (hR : Measurable R)
    (hperm : ∀ x f (e : Equiv.Perm (Fin d)), R (x,f) → R (x,f ∘ e))
    (huniq : ∀ x f g, R (x,f) → R (x,g) → ∃ e : Equiv.Perm (Fin d), f ∘ e = g) :
    ∃ σ : α → Fin d → β, Measurable σ ∧ ∀ x, (∃ f, R (x,f)) → R (x,σ x) := by
  let l := embeddingReal β
  let S := {p : α × (Fin d → β) | R p ∧ Monotone (l ∘ p.2)}
  have hs : MeasurableSet S := by
    apply Measurable.setOf
    apply hR.and
    change Measurable (fun p : α × (Fin d → β) => ∀ i j, i ≤ j → l (p.2 i) ≤ l (p.2 j))
    unfold l
    fun_prop
  letI := hs.standardBorel
  let π : S → α := fun p => p.1.1
  have hπ : Function.Injective π := by
    rintro ⟨⟨x,f⟩,hf,hf'⟩ ⟨⟨y,g⟩,hg,hg'⟩ h
    change x = y at h
    subst y
    obtain ⟨e,rfl⟩ := huniq x f g hf hg
    have h' : l ∘ f = (l ∘ f) ∘ e :=
      Tuple.unique_monotone (f:=l ∘ f) (σ:=Equiv.refl _) (τ:=e) hf' hg'
    have he : f = f ∘ e := funext fun i => (measurableEmbedding_embeddingReal β).injective (congrFun h' i)
    exact Subtype.ext (Prod.ext rfl he)
  have hm : MeasurableEmbedding π := (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hπ
  obtain ⟨σ,hσ,he⟩ := hm.exists_measurable_extend (g:=fun p : S => p.1.2)
    (measurable_snd.comp measurable_subtype_coe) (fun _ => inferInstance)
  refine ⟨σ,hσ,?_⟩
  rintro x ⟨f,hf⟩
  let e := Tuple.sort (l ∘ f)
  let p : S := ⟨(x,f ∘ e),hperm x f e hf,Tuple.monotone_sort (l ∘ f)⟩
  rw [show σ x = f ∘ e from congrFun he p]
  exact p.2.1

end
end ZilberPink.Precision.DiskMoments.FieldCover
