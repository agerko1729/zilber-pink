import ZilberPink.LowFamilyLabels
import ZilberPink.WeilTraceNearby
import ZilberPink.CharacterIndex
import ZilberPink.CharacterConnected

/-!
# A geometric character orbit is finite when every reached matrix marking carries a variation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

/-- Used only on integral traces. -/
def readTrace (A : Mat r) : ℤ := ⌊A.trace.re⌋

theorem readTrace_eq {A : Mat r} {z : ℤ} (h : A.trace = z) : readTrace A = z := by
  simp [readTrace,h]

theorem possible_trace (hb : b ∈ D.possible w a Q) : (readTrace ∘ b.label) ∈ (D.X b.proj).nearHodge r := by
  obtain ⟨V,_,_,_,hv⟩ := hb
  obtain ⟨χ,hχ⟩ := V.loopMatrices_integral_trace (classicalLine _) (D.X b.proj).w
  have he : readTrace ∘ b.label = χ := by
    funext g
    exact readTrace_eq (by rw [← hv,hχ])
  rw [he]
  exact (D.X b.proj).mem_nearHodge V hχ

theorem image_reached [LocPathConnectedSpace B] {α β : Type} (f : α → β) (b : (D.sheets α).Total) (x : B) :
    (D.sheets β).reached (D.mapRaw f b) x ⊆ (fun g => f ∘ g) '' (D.sheets α).reached b x := by
  intro g hg
  obtain ⟨⟨y,h⟩,he⟩ := D.surjective_mapSystem b f ⟨x,⟨g,hg⟩⟩
  have hy : y = x := congrArg Sheets.Total.proj he
  subst y
  exact ⟨h.val,h.property,congrArg Subtype.val (eq_of_heq (Sheets.Total.mk.inj he).2)⟩

/-- Only the integral trace orbit is asserted to be finite. -/
theorem finite_trace_of_possible [LocPathConnectedSpace B]
    (h : ∀ c, Joined b c → c ∈ D.possible w a Q) :
    (D.stabilizer (D.mapRaw readTrace b)).FiniteIndex := by
  have hf : ((D.sheets ℤ).reached (D.mapRaw readTrace b) b.proj).Finite := by
    apply ((D.X b.proj).finite_nearHodge r).subset
    intro g hg
    obtain ⟨z,hz,rfl⟩ := D.image_reached readTrace b b.proj hg
    exact D.possible_trace (h ⟨b.proj,z⟩ hz)
  rw [Subgroup.finiteIndex_iff,D.index_eq_card]
  exact ((ncard_pos hf).mpr ⟨_,Joined.refl _⟩).ne'

end Family
end
end ZilberPink.Energy.Characters
