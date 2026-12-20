import ZilberPink.AmplifyMaps
import ZilberPink.AmplifiedValue
import ZilberPink.AALArithmeticCurve

/-!
# Rational open restrictions carrying a coordinate and its translates
-/

namespace ZilberPink.Coordinates.CMSweep

open Set Function Topology MvPolynomial AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {d : ℕ} (q : RatPol d) (hq : q ≠ 0)

theorem stable_open : (openObj q hq).M.StableOverAlgebraics :=
  stable _ (rationalMap_algebraic q) _

def scalar (j : Fin d) (x : (openObj q hq).X) := (back _ x).val j

theorem scalar_ext {x y : (openObj q hq).X} (he : ∀ j, scalar q hq j x = scalar q hq j y) : x = y :=
  (show Function.LeftInverse (into _) (back (rationalMap d q)) from into_back _).injective
    (Subtype.ext (funext he))

theorem scalar_closed (j : Fin d) (c : ℂ) : IsClosed {x | scalar q hq j x = c} := by
  have h := closed_zero (rationalMap d q) (rationalMap_ne hq) (X j - C c)
  simpa only [map_sub,eval_X,eval_C,sub_eq_zero,scalar] using h

theorem scalar_act (j : Fin d) (σ : ArithmeticAut) (x : (openObj q hq).X) :
    scalar q hq j ((stable_open q hq).act σ x) = σ (scalar q hq j x) :=
  congrFun ((stable_open q hq).chart_act σ (nonzero _ x)).2 j.succ

structure Cut (j : Fin d) (n : ℕ) where
  p : RatPol d
  hp : p ≠ 0
  b : ℕ
  hb : Amplify.cut b n ≠ 0
  τ : (openObj p hp).X → (openObj q hq).X
  same : (openObj p hp).M.SameCoordinates (openObj q hq).M τ
  embedding : IsOpenEmbedding τ
  π : (openObj p hp).X → (Amplify.base b hb).X
  regular : (openObj p hp).M.RegularInCharts (Amplify.base b hb).M π
  coord : ∀ x, (back _ (π x)).val 0 = scalar q hq j (τ x)

theorem exists_cut (j : Fin d) (n : ℕ) (x : (openObj q hq).X) :
    ∃ A : Cut q hq j n, x ∈ range A.τ := by
  obtain ⟨b,hb⟩ := Amplify.exists_offset n (fun _ => scalar q hq j x)
  have hn : Amplify.cut b n ≠ 0 := fun he => hb (by rw [he,map_zero,map_zero])
  let p := q * bind₁ (fun _ => X j) (Amplify.cut b n)
  have he (u : Vec d) : u ∈ region (rationalMap d p) ↔ u ∈ region (rationalMap d q) ∧
      (fun _ => u j) ∈ region (rationalMap 1 (Amplify.cut b n)) := by
    change value u p ≠ 0 ↔ value u q ≠ 0 ∧ value (fun _ => u j) (Amplify.cut b n) ≠ 0
    simp only [p,map_mul,mul_ne_zero_iff,value_bind,value_X]
  have hx : (back _ x).val ∈ region (rationalMap d p) := (he _).mpr ⟨(back _ x).property,hb⟩
  have hp : p ≠ 0 := fun hh => hx (by rw [hh,map_zero,map_zero])
  let τ (u : (openObj p hp).X) : (openObj q hq).X :=
    ⟨u.val,fun hh => ((he _).mp (back _ u).property).1 (hh (nonzero _ u))⟩
  have hs : (openObj p hp).M.SameCoordinates (openObj q hq).M τ :=
    fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  have ht : range τ = {u | (back _ u).val ∈ region (rationalMap d p)} := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact (back _ v).property
    intro hh
    exact ⟨⟨u.val,fun h => hh (h (nonzero _ u))⟩,rfl⟩
  have ho : IsOpenEmbedding τ := ⟨hs.isEmbedding,ht.symm ▸ (closed_zero _ (rationalMap_ne hq) _).isOpen_compl⟩
  let π (u : (openObj p hp).X) : (Amplify.base b hn).X :=
    into _ ⟨fun _ => (back _ u).val j,((he _).mp (back _ u).property).2⟩
  have hr : (openObj p hp).M.RegularInCharts (Amplify.base b hn).M π := by
    refine polynomial_regular (fun _ => X j) fun u i => ?_
    simp only [π,back_into,eval_X]
  have hc (u : (openObj p hp).X) : (back _ (π u)).val 0 = scalar q hq j (τ u) := by
    dsimp only [π]
    rw [back_into]
    rfl
  exact ⟨⟨p,hp,b,hn,τ,hs,ho,π,hr,hc⟩,ht.symm ▸ hx⟩

end
end ZilberPink.Coordinates.CMSweep
