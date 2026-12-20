import ZilberPink.TubePathSquare
import ZilberPink.TubePathMark

/-!
# Reordering a small change of parameter and a fiber path
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arcs Path.Homotopic.Quotient AffineLine
variable {A : Type} {χ : (D.X x).G → A} {χ' : (D.X y).G → A}

open unitInterval
variable {z : punctured (D.X x).P} {w : punctured (D.X y).P}
    (θ : Path (D.X x).w z) (β : Path (D.inclusion x z) (D.inclusion y w))

theorem rectangle (hm : D.stationary)
    (ht : ∀ s t, (θ t).val ∈ punctured (D.X (D.projection (β s))).P)
    (hb : ∀ s t, (β t).val.2 ∈ punctured (D.X (D.projection (β s))).P) :
    ∃ (c : punctured (D.X y).P) (δ : Path (D.X y).w c) (η : Path c w),
      (∀ t, (δ t).val = (θ t).val) ∧ (∀ t, (η t).val = (β t).val.2) ∧
      (Path.Homotopic.Quotient.mk (θ.map (D.inclusion x).continuous)).trans (Path.Homotopic.Quotient.mk β) =
        (Path.Homotopic.Quotient.mk ((β.map D.projection.continuous).map D.mark.continuous)).trans
          (Path.Homotopic.Quotient.mk ((δ.trans η).map (D.inclusion y).continuous)) := by
  let u : Path x y := β.map D.projection.continuous
  let v := fun t => (β t).val.2
  have hv : Continuous v := continuous_snd.comp (continuous_subtype_val.comp β.continuous)
  have ht' (t) : (θ t).val ∈ punctured (D.X y).P := by simpa only [β.target] using ht 1 t
  have hb' (t) : v t ∈ punctured (D.X y).P := by simpa only [β.target] using hb 1 t
  let c : punctured (D.X y).P := ⟨z.val,by simpa only [θ.target] using ht' 1⟩
  let δ : Path (D.X y).w c :=
    ⟨⟨fun t => ⟨(θ t).val,ht' t⟩,(continuous_subtype_val.comp θ.continuous).subtype_mk _⟩,
      Subtype.ext ((congrArg Subtype.val θ.source).trans (hm x y)),Subtype.ext (congrArg (fun a : punctured (D.X x).P => a.val) θ.target)⟩
  let η : Path c w := ⟨⟨fun t => ⟨v t,hb' t⟩,hv.subtype_mk _⟩,
    Subtype.ext (congrArg (fun p => p.val.2) β.source),Subtype.ext (congrArg (fun p => p.val.2) β.target)⟩
  let F : C(I × I,D.Tube) := ⟨fun p => ⟨(u p.1,(θ p.2).val),ht _ _⟩,
    ((u.continuous.comp continuous_fst).prodMk ((continuous_subtype_val.comp θ.continuous).comp continuous_snd)).subtype_mk _⟩
  let G : C(I × I,D.Tube) := ⟨fun p => ⟨(u p.1,v (min p.1 p.2)),hb _ _⟩,
    ((u.continuous.comp continuous_fst).prodMk (hv.comp (continuous_fst.min continuous_snd))).subtype_mk _⟩
  let κ : Path (D.inclusion x z) (D.inclusion y c) :=
    ⟨⟨fun s => F (s,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      Subtype.ext (Prod.ext u.source (congrArg (fun a : punctured (D.X x).P => a.val) θ.target)),
      Subtype.ext (Prod.ext u.target (congrArg (fun a : punctured (D.X x).P => a.val) θ.target))⟩
  have hF := commute_edges F (α := θ.map (D.inclusion x).continuous) (β := δ.map (D.inclusion y).continuous)
    (δ := u.map D.mark.continuous) (ε := κ)
    (fun _ => Subtype.ext (Prod.ext u.source rfl)) (fun _ => Subtype.ext (Prod.ext u.target rfl))
    (fun t => Subtype.ext (Prod.ext rfl ((congrArg Subtype.val θ.source).trans (hm x (u t))))) (fun _ => rfl)
  have hG : (Path.Homotopic.Quotient.mk (.refl (D.inclusion x z))).trans (Path.Homotopic.Quotient.mk β) =
      (Path.Homotopic.Quotient.mk κ).trans (Path.Homotopic.Quotient.mk (η.map (D.inclusion y).continuous)) := by
    apply commute_edges G
    · intro t
      refine Subtype.ext (Prod.ext u.source ?_)
      change v (min 0 t) = z.val
      rw [min_eq_left (show (0 : I) ≤ t from t.property.1)]
      exact congrArg (fun p => p.val.2) β.source
    · intro t
      exact Subtype.ext (Prod.ext u.target (congrArg v (min_eq_right t.property.2)))
    · intro t
      refine Subtype.ext (Prod.ext rfl ?_)
      change v (min t 0) = (θ 1).val
      rw [min_eq_right (show (0 : I) ≤ t from t.property.1),θ.target]
      exact congrArg (fun p => p.val.2) β.source
    · intro t
      exact Subtype.ext (Prod.ext rfl (congrArg v (min_eq_left t.property.2)))
  refine ⟨c,δ,η,fun _ => rfl,fun _ => rfl,?_⟩
  have hk := (refl_trans (Path.Homotopic.Quotient.mk β)).symm.trans hG
  rw [hk,← trans_assoc]
  erw [hF,trans_assoc,Path.map_trans,mk_trans]
  rfl

end Family
end
end ZilberPink.Energy.Characters
