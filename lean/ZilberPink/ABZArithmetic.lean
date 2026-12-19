import ZilberPink.ABZExceptional
import ZilberPink.ABZDefined

/-!
# Arithmetic inputs under equivariant regular pullback

Finiteness alone requires descent of the exceptional set.
Descent of the optima themselves is used only for the
stronger conclusion about their fields of definition.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

/-- Complex competitors and optima inside arithmetic closed inputs. -/
def ArithmeticOptimaFinite (V : Variation N r) : Prop :=
  ∀ A : Set T, Chow.DefinedOverAlgebraics N.chow A → (optima V.data.e (inside A)).Finite

def ArithmeticOptimaDescend (V : Variation N r) : Prop :=
  ∀ A : Set T, Chow.DefinedOverAlgebraics N.chow A →
    FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics N.chow (Z : Set T)) A

variable {V : Variation N r} (hf : M.RegularInCharts N f) (hs : N.Smooth)
    (hM : M.StableOverAlgebraics) (hN : N.StableOverAlgebraics)
    (he : ∀ σ x, f (hM.act σ x) = hN.act σ (f x))

include hs he

theorem ArithmeticOptimaFinite.pullback (h : V.ArithmeticOptimaFinite) :
    (V.pullback hf).ArithmeticOptimaFinite := by
  intro A hA
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos (Classical.arbitrary X)) hA)
  have ha := hf.pullback_induction V hs (Allowed := Chow.DefinedOverAlgebraics M.chow)
    (P := fun _ => True) (Q := fun _ => True)
    (fun _ hc hd _ hz => hM.component_defined hc hd hz)
    (fun Y hd => ⟨hf.exceptional_lt Y,hf.exceptional_defined hM hN he hd⟩)
    (fun _ hd => ⟨h _ (hf.imageClosure_defined hM hN he hd),fun _ _ => trivial⟩)
    (fun _ _ _ _ _ _ => trivial) hc hA
  exact ha.1

theorem ArithmeticOptimaDescend.pullback (h : V.ArithmeticOptimaDescend) :
    (V.pullback hf).ArithmeticOptimaDescend := by
  intro A hA
  apply hf.pullback_induction V hs (Allowed := Chow.DefinedOverAlgebraics M.chow)
    (Q := fun Z => Chow.DefinedOverAlgebraics N.chow (Z : Set T))
    (fun _ hc hd _ hz => hM.component_defined hc hd hz)
    (fun Y hd => ⟨hf.exceptional_lt Y,hf.exceptional_defined hM hN he hd⟩)
    (fun _ hd => h _ (hf.imageClosure_defined hM hN he hd))
    (fun Y hd U hU _ hz => hM.component_defined (Y.isClosed.inter (U.isClosed.preimage hf.continuous))
      (hf.inverse_inter_defined hM hN he hd hU) hz)
    (M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos (Classical.arbitrary X)) hA)) hA

end ZilberPink.Coordinates.Variation
