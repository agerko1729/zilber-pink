import ZilberPink.CharacterOverlap
import ZilberPink.CharacterCover

/-!
# The individual punctures form a covering of the parameter sheets
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

def atSite (x : B) : Fin q ≃ ((D.X x).P : Set ℂ) :=
  (Equiv.ofInjective (D.sites x) (D.sites x).injective).trans (Equiv.setCongr (D.cover x))

def siteTr (x y : B) (hy : y ∈ (D.chart x).patch) :
    ((D.X x).P : Set ℂ) ≃ ((D.X y).P : Set ℂ) :=
  let g := ((D.chart x).e y hy).map
  g.toEquiv.subtypeEquiv (by
    intro z
    have he : g '' ((D.X x).P : Set ℂ) = ((D.X y).P : Set ℂ) := by
      rw [← D.cover,← range_comp,show g ∘ D.sites x = D.branch x y from funext ((D.chart x).values y hy),
        (D.chart x).cover y hy]
    rw [← he]
    exact (g.injective.mem_set_image).symm)

def siteSheets : Sheets B (fun x => ((D.X x).P : Set ℂ)) where
  patch x := (D.chart x).patch
  mem x := (D.chart x).mem
  opened x := (D.chart x).opened
  tr := D.siteTr
  self x a := by
    apply Subtype.ext
    change ((D.chart x).e x _).map a = a.val
    rw [(D.chart x).self]
    rfl
  agree x y hy := ((D.chart x).agree_sites (D.chart y) hy).mono
    fun _ hh h k a => Subtype.ext (hh h k a.property).symm

def siteLabel (x : B) (i : Fin q) : D.siteSheets.Total := ⟨x,D.atSite x i⟩

def site (v : D.siteSheets.Total) : ℂ := v.label.val

def siteIndex (v : D.siteSheets.Total) : Fin q := (D.atSite v.proj).symm v.label

theorem site_germ (v : D.siteSheets.Total) :
    D.site =ᶠ[𝓝 v] fun w => D.branch v.proj w.proj (D.siteIndex v) := by
  have hv : v ∈ D.siteSheets.band v.proj {v.label} :=
    ⟨_,((D.siteSheets.tr _ _ _).symm_apply_eq).mpr (D.siteSheets.self _ _).symm⟩
  filter_upwards [(D.siteSheets.open_band _ _).eventually_mem hv] with w hw
  obtain ⟨k,he⟩ := hw
  have hh := ((D.siteSheets.tr _ _ k).symm_apply_eq).mp he
  have hi : D.sites v.proj (D.siteIndex v) = v.label.val :=
    congrArg Subtype.val ((D.atSite _).apply_symm_apply _)
  exact (congrArg Subtype.val hh).trans
    ((congrArg ((D.chart v.proj).e w.proj k).map hi.symm).trans ((D.chart _).values w.proj k (D.siteIndex v)))

end Family

end
end ZilberPink.Energy.Characters
