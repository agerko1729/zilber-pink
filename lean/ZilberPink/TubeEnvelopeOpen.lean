import ZilberPink.ArithmeticProjectionStratum
import ZilberPink.AffinePrincipalArithmetic
import ZilberPink.AffinePrincipalDimension

/-!
# A smooth invariant open around the generating point of an arithmetic envelope
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function
noncomputable section

variable {A : ModelObj} (hA : A.M.StableOverAlgebraics) (x : A.X)

theorem exists_envelope_open {U : Set A.X} (ho : IsOpen U) (hi : ∀ σ, MapsTo (hA.act σ) U U) (hx : x ∈ U) :
    ∃ L : Spread.OpenModel A hA (hA.envelope (point x)), ∃ b : L.obj.X,
      L.val b = x ∧ L.obj.M.arithmeticClosure {b} = univ ∧ L.U ⊆ U := by
  let Y := hA.envelope (point x)
  let G := A.M.goodCoordinates Y (Order.height Y).toNat
  have hg : ∀ σ, MapsTo (hA.act σ) G G := hA.mapsTo_goodCoordinates (hA.mapsTo_envelope _) _
  have hG : IsOpen G := A.M.isOpen_goodCoordinates _ _
  have hm : x ∈ G := by
    by_contra hn
    have hh := hA.defined_of_mapsTo hG.isClosed_compl (hA.mapsTo_compl hg)
    have hl : (Y : Set A.X) ⊆ Gᶜ := A.M.arithmeticClosure_minimal hh (singleton_subset_iff.mpr hn)
    obtain ⟨u,hu,hv⟩ := A.M.exists_goodCoordinates Y
    exact hl hv hu
  have hy : x ∈ (Y : Set A.X) := hA.le_envelope _ rfl
  let L : Spread.OpenModel A hA Y :=
    ⟨U ∩ G,ho.inter hG,⟨x,⟨hx,hm⟩,hy⟩,fun σ t h =>
      ⟨⟨hi σ h.1.1,hg σ h.1.2⟩,hA.mapsTo_envelope _ σ h.2⟩,fun _ h => h.1.2⟩
  let b : L.obj.X := ⟨x,⟨hx,hm⟩,hy⟩
  exact ⟨L,b,rfl,L.generic b rfl,inter_subset_left⟩

open AffinePrincipal

theorem exists_affine_tuple {q : ℕ} (u : Vec q) :
    ∃ (T : ModelObj) (_ : T.M.StableOverAlgebraics) (j : Fin T.n) (s : Fin q → Fin T.n) (x : T.X),
      (∀ t, T.M.rep t j ≠ 0) ∧ T.M.chart j x ∘ s = u ∧
      Injective (fun t => T.M.chart j t ∘ s) ∧ sdim (whole T.X) = q := by
  let p : PrimeChart.Pol q := 1
  have hp : p ≠ 0 := one_ne_zero
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro e
    simp only [p,MvPolynomial.coeff_one]
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  let v : region p := ⟨u,by simp [region,p]⟩
  refine ⟨obj p hp,stable p ha hp,(0 : Fin (q+1)),Fin.succ,into p v,nonzero p,?_,?_,dimension p hp⟩
  · exact congrArg Subtype.val (back_into p v)
  intro x y h
  have he : back p x = back p y := Subtype.ext h
  exact (into_back p x).symm.trans ((congrArg (into p) he).trans (into_back p y))

end
end ZilberPink.Coordinates.TubeModel
