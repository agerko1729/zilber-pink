import ZilberPink.CharacterCover

/-!
# Hausdorff total spaces and restriction to invariant sheets
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Sheets
variable {B : Type*} [TopologicalSpace B] {L : B → Type*} (D : Sheets B L)

def Invariant (S : ∀ x, Set (L x)) : Prop :=
  ∀ x y (h : y ∈ D.patch x) a, a ∈ S x ↔ D.tr x y h a ∈ S y

def restrict {S : ∀ x, Set (L x)} (h : D.Invariant S) : Sheets B (fun x => S x) where
  patch := D.patch
  mem := D.mem
  opened := D.opened
  tr x y k := (D.tr x y k).subtypeEquiv (h _ _ _)
  self _ _ := Subtype.ext (D.self ..)
  agree x y k := (D.agree x y k).mono fun _ he j l a => Subtype.ext (he j l a.val)

theorem mem_band (x : B) (a : L x) : (⟨x,a⟩ : D.Total) ∈ D.band x {a} := by
  refine ⟨D.mem x,?_⟩
  change (D.tr x x _).symm a = a
  exact (D.tr x x _).symm_apply_eq.mpr (D.self _ _).symm

theorem band_point {x : B} {a : L x} {v : D.Total} (h : v ∈ D.band x {a}) :
    ∃ k : v.proj ∈ D.patch x, v = D.point x a v.proj k := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,congrArg (Total.mk _) ((D.tr x v.proj k).symm_apply_eq.mp hk)⟩

instance [T2Space B] : T2Space D.Total := by
  refine ⟨?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  by_cases he : x = y
  · subst y
    refine ⟨_,_,D.open_band x {a},D.open_band x {b},D.mem_band x a,D.mem_band x b,Set.disjoint_left.mpr ?_⟩
    rintro z ⟨_,ha⟩ ⟨_,hb⟩
    exact h (congrArg (Total.mk x) (ha.symm.trans hb))
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation he
  exact ⟨_,_,hu.preimage D.continuous_proj,hv.preimage D.continuous_proj,hx,hy,hd.preimage _⟩

theorem eventually_point (u : D.Total) :
    ∀ᶠ v in 𝓝 u, ∃ h : v.proj ∈ D.patch u.proj, v = D.point u.proj u.label v.proj h :=
  ((D.open_band _ _).eventually_mem (D.mem_band u.proj u.label)).mono fun _ h => D.band_point h

end Sheets

end
end ZilberPink.Energy.Characters
