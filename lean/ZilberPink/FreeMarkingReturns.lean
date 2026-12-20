import ZilberPink.FreeMarkingAction

/-!
# Transporting entire projected monodromy germs between markings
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

variable {S : Set (Path x x)} {u : Vec n → Fin l → ℂ} {a b : Vec n} {f : Vec h → Vec q}

def source (C : Specialization.Chart p n) := base h r ∘ C.g

def active (C : Specialization.Chart p n) (w : Vec h → Space d l) := marked w ∘ C.g

theorem return_change (ha : OnProfile (active C w) u a) (hs : MovingTests (punctures u a) x S)
    (N : Mat r) (hn : N.det ≠ 0) (he : C.g b = changeMark N (C.g a)) (γ : S) :
    returns S (active C w) b γ = N⁻¹ * returns S (active C w) a γ * N := by
  let W := active C w
  have hA : (fun t => system d l (W b,t)) = (fun t => system d l (W a,t)) := by
    simp only [W,active,Function.comp_apply,marked,system_mark,he,preserves_base]
  have hB : framePart (W b) = framePart (W a) * N := by
    simp only [W,active,Function.comp_apply,marked,frame_mark,he,changeMark,matrix_pack]
  change returnMatrix (fun t => system d l (W b,t)) γ.val (framePart (W b)) =
    N⁻¹ * returnMatrix (fun t => system d l (W a,t)) γ.val (framePart (W a)) * N
  rw [hA,hB]
  refine returnMatrix_mul ?_ _ _ hn
  intro t
  obtain ⟨y,m,_,_,he⟩ := hs
  have ht : (γ.val t).val ∉ punctures u a := by rw [← he _ γ.property t];exact (m γ.val t).property
  exact (analytic_system ha.denominator ht).comp (analyticAt_const.prod analyticAt_id)

theorem move_mark (H : Saturated (markingSlots h r) p) (ha : Good C a) (hb : Good C b)
    (hm : ∀ᶠ t in 𝓝 a, OnProfile (active C w) u t ∧ MovingTests (punctures u t) x S)
    (hn : OnProfile (active C w) u b) (he : Same (markingSlots h r) (C.g a) (C.g b)) :
    LevelMap (returns S (active C w)) (f ∘ source C) a b := by
  have h₀ := hm.self_of_nhds
  obtain ⟨N,hN,hc⟩ := mark_transitive ((same_iff_base _ _).mp he) h₀.1.frame hn.frame
  obtain ⟨L,hL,hl⟩ := Good.move H ha hb (changeMark_analytic N _).continuousAt hc
    fun y => (same_iff_base _ _).mpr (preserves_base N y).symm
  refine ⟨L,hL,?_⟩
  filter_upwards [hm,hl] with t ht hl he
  constructor
  · funext γ
    rw [return_change ht.1 ht.2 N hN hl,return_change h₀.1 h₀.2 N hN hc.symm,he]
  simp only [source,Function.comp_apply,hl,preserves_base]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
