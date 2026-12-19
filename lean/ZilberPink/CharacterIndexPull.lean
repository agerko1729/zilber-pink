import ZilberPink.CharacterIndex
import ZilberPink.CharacterStabilizerPull

/-!
# Passing a finite geometric orbit through a map of finite index
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B C A : Type} [TopologicalSpace B] [TopologicalSpace C]
    [LocPathConnectedSpace B] [LocPathConnectedSpace C]
    {q : ℕ} (D : Family B q) (f : C(C,B)) (a : ((D.pull f).sheets A).Total)

theorem orbit_index_dvd :
    (D.stabilizer (D.forward f a)).index ∣
      ((D.pull f).stabilizer a).index * (FundamentalGroup.map f a.proj).range.index := by
  let φ := FundamentalGroup.map f a.proj
  let S := D.stabilizer (D.forward f a)
  rw [D.stabilizer_pull]
  have hk : φ.ker ≤ S.comap φ := fun x hx => by
    change φ x ∈ S
    rw [MonoidHom.mem_ker.mp hx]
    exact S.one_mem
  have hh := Subgroup.index_dvd_of_le (show (S.comap φ).map φ ≤ S from Subgroup.map_le_iff_le_comap.mpr le_rfl)
  rwa [Subgroup.index_map,sup_of_le_left hk] at hh

theorem finite_orbit_of_pull (hf : (FundamentalGroup.map f a.proj).range.FiniteIndex)
    (ha : ((D.pull f).stabilizer a).FiniteIndex) :
    ((D.sheets A).reached (D.forward f a) (f a.proj)).Finite ∧
    ((D.sheets A).reached (D.forward f a) (f a.proj)).ncard ≤
      ((D.pull f).stabilizer a).index * (FundamentalGroup.map f a.proj).range.index := by
  have hd := D.orbit_index_dvd f a
  rw [D.index_eq_card] at hd
  have hn := mul_ne_zero (Subgroup.finiteIndex_iff.mp ha) (Subgroup.finiteIndex_iff.mp hf)
  exact ⟨finite_of_ncard_ne_zero (ne_zero_of_dvd_ne_zero hn hd),Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩

end Family

end
end ZilberPink.Energy.Characters
