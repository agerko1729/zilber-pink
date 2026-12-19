import ZilberPink.CharacterStabilizer
import ZilberPink.CharacterIntegral
import ZilberPink.ZTSpectral

/-!
# A precision bound with no analytic assumptions in period dimension zero
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Hermitian PathCover Coordinates Coordinates.AffineLine

variable {r : ℕ} {X : Plane}

theorem trace_le_of_finite {ρ : X.G →* Hermitian.Mat r} (h : (range ρ).Finite) (a : X.G) :
    ‖(ρ a).trace‖ ≤ r := by
  apply PolynomialGrowth.trace_bound
  intro i j
  obtain ⟨C,hC⟩ := (h.image (fun T : Hermitian.Mat r => ‖T i j‖)).bddAbove
  refine ⟨C,0,fun n => ?_⟩
  rw [pow_zero,mul_one,← map_pow]
  exact hC ⟨_,mem_range_self _,rfl⟩

namespace Family
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {q : ℕ} (D : Family B q) (b : (D.sheets ℤ).Total) (m : ℕ)

theorem bijective_of_bounded (h : ∀ a, 2 * |b.label a| < (2:ℤ)^m) :
    Bijective (D.reduce m b) := by
  have hi : (D.sheets ℤ).Invariant (fun _ => {χ | ∀ a, 2*|χ a| < (2:ℤ)^m}) := by
    intro x y hy χ
    let e := ((D.chart x).e y hy).loops
    change (∀ a, 2*|χ a| < (2:ℤ)^m) ↔ ∀ a, 2*|χ (e.symm a)| < (2:ℤ)^m
    exact ⟨fun hu a => hu _,fun hu a => by simpa using hu (e a)⟩
  have hb (u : (D.system b).Total) : ∀ a, 2 * |u.label.val a| < (2:ℤ)^m :=
    hi.propagate _ b ⟨u.proj,u.label.val⟩ h u.label.property
  refine ⟨?_,D.surjective_mapSystem b _⟩
  intro u v he
  obtain ⟨x,u⟩ := u
  obtain ⟨y,v⟩ := v
  have hx : x = y := congrArg Sheets.Total.proj he
  subst y
  have h : (fun a => (u.val a : ZMod (2^m))) = fun a => (v.val a : ZMod (2^m)) :=
    congrArg Subtype.val (eq_of_heq (Sheets.Total.mk.inj he).2)
  have hh : u.val = v.val := funext fun a => eq_of_small_modEq
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h a)) (hb ⟨x,u⟩ a) (hb ⟨x,v⟩ a)
  exact congrArg (Sheets.Total.mk x) (Subtype.ext hh)

theorem stabilizer_of_zero
    (V : Variation (model (D.X b.proj).P) r)
    (hV : V.data.p (whole (Space (D.X b.proj).P)) = 0)
    (htr : ∀ a, (V.loopMatrices (classicalLine _) (D.X b.proj).w a).trace = (b.label a : ℂ))
    (hm : 2*r < 2^m) :
    Bijective (D.reduce m b) ∧ D.stabilizer b = D.stabilizer (D.reduced m b) := by
  let X := D.X b.proj
  have hf := (V.loopMatrices_finite_iff_period (smooth X.P) (classicalLine X.P) X.w).mpr hV
  have hb (a) : 2*|b.label a| < (2:ℤ)^m := by
    have hh := trace_le_of_finite (X := X) hf a
    rw [htr,Complex.norm_intCast] at hh
    have he : |b.label a| ≤ (r:ℤ) := by exact_mod_cast hh
    have h' : 2*(r:ℤ) < (2:ℤ)^m := by exact_mod_cast hm
    omega
  have hu := D.bijective_of_bounded b m hb
  exact ⟨hu,D.stabilizer_eq m b hu.1⟩

end Family

end
end ZilberPink.Energy.Characters
