import ZilberPink.TubeModelFiber
import ZilberPink.TubePathAction
import ZilberPink.ZNMap

/-!
# Equivariant filtrations on the cover of a tube of punctured lines
-/

namespace ZilberPink.Energy.Characters.Family.VerticalLift

open Function Set Coordinates PathCover TubeModel
noncomputable section

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q r : ℕ} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {x : T.M.Points} {V : Variation (AffineLine.model (F.X x).P) r}
    {J : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X x).w)}
    (L : F.VerticalLift x V J) (h : Presents v F)

abbrev marked := h.fiber x (ClosedFamily.mark (F.X x).w)

def tubeLoops : (obj v).M.Loops (marked (x:=x) h) →* FundamentalGroup F.Tube (F.mark x) :=
  FundamentalGroup.map ⟨h.homeo,h.homeo.continuous⟩ _

abbrev subgroup := L.H.comap (tubeLoops h)

def intoTube : L.subgroup h →* L.H where
  toFun g := ⟨tubeLoops h g.val,g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def HasFlags : Prop :=
  ∃ D : DeckFiltration (obj v) (marked (x:=x) h) 0 J.moving.variation.label (form (E:=J)),
    ∀ (g : L.subgroup h) z p, (L.act (L.intoTube h g)).mulVec ''
      piece J.moving.variation.label (D.H (deck g.val z)) p = piece J.moving.variation.label (D.H z) p

variable (H : Total (F.mark x) → Mat J.s)
    (hp : ∀ z, Polarized 0 J.moving.variation.label (form (E:=J)) (H z))
    (ha : ∀ {d : ℕ} (f : Vec d → (obj v).X) (g : Vec d → Total (F.mark x)),
      (obj v).M.Plot f → ContinuousAt g 0 → (∀ t, (g t).proj = h.homeo ((obj v).M.point (f t))) →
        ∃ B, HorizontalFrame J.moving.variation.label (H ∘ g) B)
include hp ha

theorem hasFlags_of_tube (he : ∀ (g : L.H) z p, (L.act g).mulVec ''
    piece J.moving.variation.label (H (deck g.val z)) p = piece J.moving.variation.label (H z) p) :
    L.HasFlags h := by
  let j : C((obj v).M.Points,F.Tube) := ⟨h.homeo,h.homeo.continuous⟩
  let b : (obj v).Universal (marked (x:=x) h) → Total (F.mark x) := imagePath j
  let D : DeckFiltration (obj v) (marked (x:=x) h) 0 J.moving.variation.label (form (E:=J)) :=
    { H := H ∘ b
      polarized := fun z => hp (b z)
      horizontal := fun f g hf hg he => ha f (b ∘ g) hf
        ((continuous_imagePath j).continuousAt.comp_of_eq hg rfl) (fun t => congrArg j (he t)) }
  refine ⟨D,fun g z p => ?_⟩
  have hb : b (deck g.val z) = deck (L.intoTube h g).val (b z) := imagePath_deck j g.val z
  change (L.act _).mulVec '' piece _ (H (b (deck g.val z))) p = piece _ (H (b z)) p
  rw [hb]
  exact he _ _ p

theorem hasFlags_of_steps (he : ∀ (g : L.H) z p, (L.act g).mulVec ''
    step J.moving.variation.label (H (deck g.val z)) p = step J.moving.variation.label (H z) p) :
    L.HasFlags h :=
  L.hasFlags_of_tube h H hp ha (fun g z p =>
    (L.rationalChange g).piece_image_of_step (hp _) (hp _) (he g z) p)

end
end ZilberPink.Energy.Characters.Family.VerticalLift
