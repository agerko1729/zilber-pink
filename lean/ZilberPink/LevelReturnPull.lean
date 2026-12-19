import ZilberPink.OrbitComponentPullEquations
import ZilberPink.OrbitComponentJoined

/-!
# Coordinates on the pullback of a level cover
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open HodgeSum
namespace CoordinateCover
variable (C : CoordinateCover π b) {m : ℕ} {S : Set (Vec m)} {ι : Fin n → Fin m}
    (hs : MapsTo (fun v => v ∘ ι) S C.base)

def pullCoords : CoordinateCover (Fin.castAdd q : Fin m → Fin (m+q)) b :=
  C.pull S (fun v => v ∘ ι) (continuous_pi (fun i => continuous_apply (ι i))).continuousOn hs

def point {v : Vec m} (hv : v ∈ S) (z : C.total) (hz : z.val ∘ π = v ∘ ι) : (C.pullCoords hs).total :=
  ⟨Fin.append v z.val,by
    change left _ ∈ S ∧ right _ ∈ C.total ∧ right _ ∘ π = left _ ∘ ι
    simp only [left_append,right_append]
    exact ⟨hv,z.property,hz⟩⟩

theorem point_projects {v : Vec m} (hv : v ∈ S) (z : C.total) (hz : z.val ∘ π = v ∘ ι) :
    (C.point hs hv z hz).val ∘ Fin.castAdd q = v := left_append ..

theorem path_above {U : Set (Vec m)} {z w : Vec (m+q)}
    (h : JoinedIn ((C.pullCoords hs).above U) z w) :
    JoinedIn (C.above ((fun v => v ∘ ι) '' U)) (right z) (right w) := by
  have hc : Continuous (right : Vec (m+q) → Vec q) := continuous_pi fun i => continuous_apply (Fin.natAdd m i)
  apply (h.map_continuousOn hc.continuousOn).mono
  rintro v ⟨u,hu,rfl⟩
  exact ⟨hu.1.2.1,left u,hu.2,hu.1.2.2.symm⟩

end CoordinateCover
end
end ZilberPink.SheetReturns
