import ZilberPink.RationalPowerTraces
import ZilberPink.EAClasses
import ZilberPink.PeriodGeometry

/-!
# The special families of full weight-zero systems on one base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ModelObj

variable (B : ModelObj)

def movingSpecials : Set (Subvariety B.X) :=
  {Z | ∃ (r : ℕ) (V : Variation B.M r) (z : B.X), V.weight = 0 ∧
    V.FullMonodromyLie B.smooth z ∧ Z ∈ V.data.special}

theorem countable_movingSpecials : B.movingSpecials.Countable := by
  let T := fun r => {V : Variation B.M r | V.weight = 0 ∧ ∃ z, V.FullMonodromyLie B.smooth z}
  choose L hL he using fun r => B.finite_defect_representatives (T r) (fun _ h => h.1) (fun _ h => h.2)
  have hc (r : ℕ) (W : Variation B.M r) : W.data.special.Countable := by
    let z := Classical.arbitrary B.X
    obtain ⟨Γ,hΓ,hl⟩ := W.exists_arithmeticLevel B.smooth z
    exact W.countable_special_smooth B.smooth (W.domainGeometry B.smooth hΓ hl.domain).1
  have ht : (⋃ r, ⋃ W : ↥(L r), W.val.data.special).Countable :=
    countable_iUnion fun r => countable_iUnion fun W => hc r W.val
  refine ht.mono ?_
  rintro Z ⟨r,V,z,hw,hV,hz⟩
  obtain ⟨W,hW,h⟩ := he r V ⟨hw,z,hV⟩
  have hk (Y : Subvariety B.X) : V.data.a Y = W.data.a Y + 0 := by
    have hy := congrFun h Y
    change V.data.a Y - sdim Y = W.data.a Y - sdim Y at hy
    omega
  rw [V.special_eq_of_orbit_shift B.smooth hk] at hz
  exact mem_iUnion₂.mpr ⟨r,⟨W,hW⟩,hz⟩

end ModelObj
end
end ZilberPink.Coordinates
