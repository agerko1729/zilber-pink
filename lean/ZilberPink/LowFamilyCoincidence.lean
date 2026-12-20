import ZilberPink.LowFamilyLabels

/-!
# Equality of a sheet condition and a local marked transport condition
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

variable {e : Change (D.X b.proj) (D.X c.proj)} {V : Variation (model (D.X b.proj).P) r}

theorem possible_iff_carries (hm : D.stationary) (hg : Generates S) (he : D.aligned b c S e)
    (hv : D.represents b w a Q V) :
    c ∈ D.possible w a Q ↔ Carries V (D.X b.proj).w S (D.X c.proj).P := by
  let X := D.X b.proj
  let Y := D.X c.proj
  let ρ := V.loopMatrices (classicalLine _) X.w
  constructor
  · rintro ⟨U,hw,ha,hQ,hm'⟩
    refine ⟨U,Y.w,e.onPath,hm _ _,hw.trans hv.1.symm,ha.trans hv.2.1.symm,hQ.trans hv.2.2.1.symm,
      hg.change e,fun γ hγ => ⟨he.2 γ hγ,?_⟩⟩
    rw [hm',hv.2.2.2,← e.loops_apply,he.1]
  rintro ⟨U,y,f,hy,hw,ha,hQ,_,hh⟩
  have hz : y = (D.X c.proj).w := Subtype.ext (hy.trans (hm _ _))
  subst y
  let τ := U.loopMatrices (classicalLine _) Y.w
  have hc (g : X.G) : τ (e.loops g) = ρ g := by
    have hk : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hg];trivial
    induction hk using Submonoid.closure_induction with
    | one => rw [map_one,map_one,map_one]
    | mul g k _ _ hg hk => rw [map_mul,map_mul,map_mul,hg,hk]
    | mem g hg =>
      obtain ⟨γ,hγ,rfl⟩ := hg
      have hl : e.onPath γ = f γ := Path.ext (funext fun t => Subtype.ext ((he.2 γ hγ t).trans ((hh γ hγ).1 t).symm))
      rw [e.loops_apply,hl]
      exact (hh γ hγ).2
  refine ⟨U,hw.trans hv.1,ha.trans hv.2.1,hQ.trans hv.2.2.1,?_⟩
  intro g
  obtain ⟨z,rfl⟩ := e.loops.surjective g
  exact (hc z).trans ((hv.2.2.2 z).trans (he.1 z).symm)

theorem near_possible_iff (hm : D.stationary) (hs : S.Finite) (hg : Generates S) (hv : D.represents b w a Q V) :
    ∀ᶠ c in 𝓝 b, c ∈ D.possible w a Q ↔ Carries V (D.X b.proj).w S (D.X c.proj).P := by
  filter_upwards [D.near_aligned hm hs] with c hc
  obtain ⟨e,he⟩ := hc
  exact D.possible_iff_carries hm hg he hv

end Family
end
end ZilberPink.Energy.Characters
