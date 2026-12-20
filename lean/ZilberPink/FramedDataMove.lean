import ZilberPink.FreeMarkingChart
import ZilberPink.FramedDataKernel

/-!
# Changes of marking with covariant additional data
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

variable {e : ℕ} {S : Set (Path x x)} {u : Vec n → Fin l → ℂ} {a b : Vec n}
    {f : Vec h → Vec q} {F : Vec (h+r*r) → Vec e}

/-- Equality of the observable is preserved by simultaneous change
of both frames. Gram matrices and tensor coordinates have this property. -/
def Covariant (F : Vec (h+r*r) → Vec e) :=
  ∀ (N : Mat r), N.det ≠ 0 → ∀ z y, F z = F y → F (changeMark N z) = F (changeMark N y)

def observed (S : Set (Path x x)) (C : Specialization.Chart p n) (w : Vec h → Space d l)
    (F : Vec (h+r*r) → Vec e) := augment (returns S (active C w)) (F ∘ C.g)

theorem move_observed (H : Saturated (markingSlots h r) p) (ha : Good C a) (hb : Good C b)
    (hm : ∀ᶠ t in 𝓝 a, OnProfile (active C w) u t ∧ MovingTests (punctures u t) x S)
    (hn : OnProfile (active C w) u b) (he : Same (markingSlots h r) (C.g a) (C.g b)) (hF : Covariant F) :
    LevelMap (observed S C w F) (f ∘ source C) a b := by
  have h₀ := hm.self_of_nhds
  obtain ⟨N,hN,hc⟩ := mark_transitive ((same_iff_base _ _).mp he) h₀.1.frame hn.frame
  obtain ⟨L,hL,hl⟩ := Good.move H ha hb (changeMark_analytic N _).continuousAt hc
    fun y => (same_iff_base _ _).mpr (preserves_base N y).symm
  refine ⟨L,hL,?_⟩
  filter_upwards [hm,hl] with t ht hl he
  have hM : returns S (active C w) t = returns S (active C w) a := congrArg Prod.fst he
  have he' : F (C.g t) = F (C.g a) := congrArg Prod.snd he
  refine ⟨Prod.ext ?_ ?_,?_⟩
  · change returns S (active C w) (L t) = returns S (active C w) b
    funext γ
    rw [return_change ht.1 ht.2 N hN hl,return_change h₀.1 h₀.2 N hN hc.symm,hM]
  · change F (C.g (L t)) = F (C.g b)
    rw [hl,← hc]
    exact hF N hN _ _ he'
  simp only [source,Function.comp_apply,hl,preserves_base]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
