import ZilberPink.ScalarEmbedding

/-!
# Closed equations recovering the principal chart and boundary inverse
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

def image := {w : Index A → valid |
  project v w ∈ F.cone ∧ project v w F.j = 1 ∧ recover v w 0 * eval (project v w) F.p = 1 ∧
    ∀ i, (w i).val = recover v w i.1 + v i}

theorem range_input : range (F.input v) = F.image v := by
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    let x := (F.base v).M.value u
    simp only [image,mem_setOf_eq,F.project_input,F.recover_input]
    exact ⟨F.inside x.val x.property.1.1,div_self x.property.1.1,inv_mul_cancel₀ x.property.1.2,fun _ => rfl⟩
  rintro ⟨hc,hj,hr,hi⟩
  have hp : eval (project v w) F.p ≠ 0 := by intro hh; simp [hh] at hr
  obtain ⟨x,hx,he⟩ := F.lift _ hc hj hp
  have hs : F.scalar x = recover v w := by
    unfold scalar
    rw [he]
    refine funext (Fin.cases ?_ (fun _ => rfl))
    exact (eq_inv_of_mul_eq_one_left hr).symm
  have hw (i) : F.shift v x i = (w i).val := by rw [shift,hs,hi]
  have hu : x ∈ F.source v := ⟨⟨hx,by rwa [he]⟩,fun i => by rw [hw];exact (w i).property⟩
  exact ⟨(F.base v).M.point ⟨x,hu⟩,funext fun i => Subtype.ext (hw i)⟩

theorem closed_input : Topology.IsClosedEmbedding (F.input v) := by
  refine ⟨F.embedding_input v,?_⟩
  rw [F.range_input]
  have h (i : Index A) : IsClosed {w : Index A → valid | (w i).val = recover v w i.1 + v i} :=
    isClosed_eq (continuous_subtype_val.comp (continuous_apply i))
      (((continuous_apply i.1).comp (continuous_recover v)).add continuous_const)
  have hh : IsClosed {w : Index A → valid | ∀ i, (w i).val = recover v w i.1 + v i} := by
    rw [setOf_forall]; exact isClosed_iInter h
  have hj := (continuous_apply F.j).comp (continuous_project v)
  have hz := ((continuous_apply (0 : Fin (A.n+1))).comp (continuous_recover v)).mul
    (F.p.continuous_eval.comp (continuous_project v))
  exact (F.closed.preimage (continuous_project v)).inter ((isClosed_eq hj continuous_const).inter
    ((isClosed_eq hz continuous_const).inter hh))

end ScalarChart
end
end ZilberPink.Coordinates
