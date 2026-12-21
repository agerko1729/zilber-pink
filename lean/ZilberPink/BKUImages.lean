import ZilberPink.BKUStatement
import ZilberPink.ConnectedEmbeddedBound
import ZilberPink.ABUDimension

/-!
# At a proper level the two dimensions are attained and unique
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {r n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

variable (hs : M.Smooth) (hl : V.DomainLevel hs z Γ) (hf : IsProperMap (V.hodgePeriodMap hg hs))

include hf hl in
theorem dimensions_iff (Y : Subvariety X) (a p : ℕ) :
    Dimensions V hg Y a p ↔ a = (V.data.a Y).toNat ∧ p = (V.data.p Y).toNat := by
  have he := (V.isClosed_domainPeriodImage_of_proper hs hg hf Y).closure_eq
  constructor
  · rintro ⟨⟨x,hx,ha⟩,t,_,ht⟩
    exact ⟨(V.regularOrbit_iff hs hx a).mp ha,V.subperiod_dimension hs hg hl Y (he.symm ▸ ht)⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨x,hx,b,q,hb,⟨t,ht,hr⟩,_⟩ := (V.geometricDefect_iff hs hg hl Y _).mpr rfl
  rw [V.subperiod_dimension hs hg hl Y hr,he] at hr
  exact ⟨⟨x,hx,(V.regularOrbit_iff hs hx _).mpr rfl⟩,t,ht,hr⟩

include hf in
theorem geometricDefect_iff (Y : Subvariety X) (d : ℤ) :
    V.GeometricDefect hg Y d ↔ ∃ a p, Dimensions V hg Y a p ∧ d = (a : ℤ) - p := by
  unfold Variation.GeometricDefect
  rw [(V.isClosed_domainPeriodImage_of_proper hs hg hf Y).closure_eq]
  exact ⟨fun ⟨x,hx,a,p,ha,hp,h⟩ => ⟨a,p,⟨⟨x,hx,ha⟩,hp⟩,h⟩,
    fun ⟨a,p,⟨⟨x,hx,ha⟩,hp⟩,h⟩ => ⟨x,hx,a,p,ha,hp,h⟩⟩

include hf in
theorem atypical_eq : atypical V hg = V.atypicalBySheaf hs hg hl := by
  rw [V.atypicalBySheaf_eq hs hg hl]
  ext Y
  simp only [atypical,Variation.atypicalByDimension,mem_setOf_eq,
    (V.isClosed_domainPeriodImage_of_proper hs hg hf (whole X)).closure_eq,geometricDefect_iff V hg hs hf]
  refine and_congr_right fun _ => or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨a,p,b,q,ha,hb,h⟩
    exact ⟨_,_,⟨b,q,hb,rfl⟩,⟨a,p,ha,rfl⟩,by omega⟩
  rintro ⟨_,_,⟨b,q,hb,rfl⟩,⟨a,p,ha,rfl⟩,h⟩
  exact ⟨a,p,b,q,ha,hb,by omega⟩

end
end ZilberPink.Coordinates.BKU
