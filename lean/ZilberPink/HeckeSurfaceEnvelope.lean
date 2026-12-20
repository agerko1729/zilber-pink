import ZilberPink.HeckeSurfaceCurves
import ZilberPink.HeckeDegreeRegular
import ZilberPink.DisjointCuspResidual

/-!
# Nonarithmetic points of a curve in a surface envelope

Each such point with two matches generates an arithmetic
curve carrying both matches, when the envelope has
dimension at most two. Finiteness of these curves and
proper intersection suffice.
-/

namespace ZilberPink.Legendre.HeckeSurface

open Set Function Coordinates AffineLine Factors DisjointCusp IsogenyHeight
noncomputable section
variable {S : ModelObj} {f : Fin 4 → S.X → Space twice} {Y : Subvariety S.X}
    (hS : S.M.StableOverAlgebraics)

theorem free_of_rank {I : Type} [Finite I] {u : I → ℂ} (h : (parameterClasses u).ncard = Nat.card I) : Free u := by
  let D := {i | u i ∉ exceptional}
  let c (i) := {j | PeriodMatch (u i) (u j)}
  have hh : (c '' D).ncard = Nat.card I := h
  have hd : D.ncard = Nat.card I := le_antisymm (ncard_le_card D) (hh ▸ ncard_image_le (toFinite D))
  have he : D = univ := by by_contra hn;exact (ncard_lt_card hn).ne hd
  have hi := injOn_of_ncard_image_eq (hh.trans hd.symm) (toFinite D)
  have ha (i : I) : i ∈ D := he.symm ▸ mem_univ i
  exact ⟨ha,fun i j hn hm => hn (hi (ha i) (ha j) ((same_class_iff (periods u) i j).mpr hm))⟩

include hS in
theorem finite_arithmetic_of_nonarithmetic (hd : sdim Y ≤ 1)
    (hn : ¬ Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X)) :
    {x ∈ (Y : Set S.X) | Chow.DefinedOverAlgebraics S.M.chow {x}}.Finite := by
  letI := S.M.t1
  have hh : ¬ hS.envelope Y ≤ Y := fun he => hn ((hS.envelope_eq_iff Y).mp (le_antisymm he (hS.le_envelope Y)))
  obtain ⟨σ,hσ⟩ := hS.exists_outside Y.isClosed hh
  have ht : ¬ (Y : Set S.X) ⊆ hS.act σ ⁻¹' (Y : Set S.X) := fun he => hσ (image_subset_iff.mpr he)
  refine (S.M.finite_proper_curve hd (Y.isClosed.inter (Y.isClosed.preimage (hS.act σ).continuous))
    inter_subset_left (fun h => ht (h.trans inter_subset_right))).subset ?_
  rintro x ⟨hx,he⟩
  have ha := hS.mapsTo_envelope (ZilberPink.point x) σ
  rw [(hS.envelope_eq_iff (ZilberPink.point x)).mpr he] at ha
  refine ⟨hx,?_⟩
  change hS.act σ x ∈ (Y : Set S.X)
  rwa [show hS.act σ x = x from ha rfl]

include hS in
theorem finite_nonarithmetic (hf : ArithmeticParameters hS f) (hi : Injective (values f))
    (hd : sdim Y ≤ 1) (hen : sdim (hS.envelope Y) ≤ 2)
    (he : ∃ x ∈ (Y : Set S.X), Free (values f x)) :
    {x ∈ (Y : Set S.X) | TwoPairs (values f x) ∧ ¬ Chow.DefinedOverAlgebraics S.M.chow {x}}.Finite := by
  letI := S.M.t1
  let D := hS.envelope Y
  have hY := hS.le_envelope Y
  obtain ⟨b,hb,hb'⟩ := he
  have hn : ¬ TwoPairs (values f b) := fun h => hb'.2 0 1 (by decide) h.1
  have hc := finite_curves hf.regular hi hen ⟨b,hY hb,hb'⟩
  have ht (Z : Subvariety S.X) (hZ : Z ∈ curves f D) : ((Y : Set S.X) ∩ (Z : Set S.X)).Finite :=
    S.M.finite_proper_curve hd (Y.isClosed.inter Z.isClosed) inter_subset_left (fun h => hn (hZ.2.2 b (h hb).2))
  refine (hc.biUnion ht).subset ?_
  rintro x ⟨hx,hm,ha⟩
  let z := ZilberPink.point x
  let Z := hS.envelope z
  have hlt : z < Z := lt_of_le_of_ne (hS.le_envelope z) (fun he => ha ((hS.envelope_eq_iff z).mp he.symm))
  have hZ : Z ≤ D := hS.envelope_le (hS.envelope_defined Y) (singleton_subset_iff.mpr (hY hx))
  have hp : Pattern f Z (values f x) := hf.pattern Subset.rfl
  have hs (y : S.X) (hy : y ∈ (Z : Set S.X)) : TwoPairs (values f y) := ⟨hp.related hy hm.1,hp.related hy hm.2⟩
  have hl : Z < D := lt_of_le_of_ne hZ (fun he => hn (hs b (he.symm ▸ hY hb)))
  have hh := sdim_strictMono S.smooth.1 hl
  have hu := sdim_strictMono S.smooth.1 hlt
  rw [show sdim z = 0 from S.point_dim x] at hu
  change sdim D ≤ 2 at hen
  have hZ' : Z ∈ curves f D := ⟨hZ,by omega,hs⟩
  exact mem_iUnion₂.mpr ⟨Z,hZ',hx,hlt.le rfl⟩

end
end ZilberPink.Legendre.HeckeSurface
