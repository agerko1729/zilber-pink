import ZilberPink.EllipticModularSystems
import ZilberPink.EllipticModularDivisors
import ZilberPink.CMHeightTuple

/-!
# Isometric marking and Hodge grading of an elliptic variation

The reference polarization is independent of the point, even
when the markings and scalar multiples in the original atlas vary.
-/

namespace ZilberPink.Legendre.CM

open Set Coordinates UpperCharts Factors
noncomputable section

variable {a : Fin 2 → ℤ} {B : Mat 2} {Q : Matrix (Fin 2) (Fin 2) ℚ}

private theorem preserves_pairing (h : Polarized 1 a Q B) {e : RationalChange 2}
    (he : ∀ u v, pairing form (e.l.mulVec u) (e.l.mulVec v) = pairing form u v) (u v : Vec 2) :
    pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v := by
  have ha (i j : Fin 2) : Q i j = -Q j i := by simpa using h.parity i j
  have hd (i : Fin 2) : Q i i = 0 := by linarith only [ha i i]
  have ht (x y : Vec 2) : pairing Q x y = (Q 1 0 : ℂ) * pairing form x y := by
    rw [alternating]
    simp only [pairing,Fin.sum_univ_two,hd,ha 0 1,Rat.cast_neg,Rat.cast_zero]
    ring
  rw [ht,ht,he]

private theorem grade_of_pieces {b : Fin 2 → ℤ} {A : Mat 2} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (he : ∀ p, piece a A p = piece b B p) : grade 1 a A = grade 1 b B := by
  have h := (1 : RationalChange 2).act_grade 1 hA hB (a := a) (b := b) (by
    intro p
    rw [RationalChange.one_l,show (1 : Mat 2).mulVec = id by funext v; exact Matrix.one_mulVec v,image_id,he])
  simpa [RationalChange.act,show (1 : RationalChange 2).v = 1 from rfl] using h

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M 2}

theorem exists_elliptic_marked_cost (h : V.IsElliptic) (hm : M.Smooth) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℚ) (U : UpperCharts M),
      (∀ x, V.pointOrbitRank x = 0 ↔ QuadraticSlope (U.value x x)) ∧
      ∀ x m, U.value x x ∈ Points m → MarkedGradeCost V Q x (2*m^2) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs⟩ := h.2
  obtain ⟨D,hD,hp⟩ := exists_positive_lattice V h.1 z
  let W := D.variation hm
  have hq (i : X) : W.Q i = D.e.pushPairing D.Q := rfl
  let U := fromOriented W h.1 s hs hq hp
  let Q := D.e.pushPairing (V.Q z)
  have he (x : X) (p : ℤ) :
      (D.marking x).l.mulVec '' piece V.label (V.H x x) p = piece label (splitting (U.value x x)) p :=
    (columnSpace_mul ..).symm.trans (fromOriented_pieces W h.1 s hs hq hp (W.covers x) p)
  refine ⟨Q,U,?_,?_⟩
  · intro x
    let P := ellipticFactor (D.marking x) (V.polarized x x (V.covers x)).basis (U.pos x x (U.covers x)) (he x)
    rw [P.pointOrbitRank h.1,Int.natCast_eq_zero,classes_ncard_eq_zero]
    exact ⟨fun k => k (),fun k _ => k⟩
  intro x m hx
  obtain ⟨f,hf,hif,hF,hg⟩ := exists_marked_grade_bound hx
  let e := D.marking x
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  have h₀ : e = D.e * V.transportChange γ := by rw [hγ]; rfl
  have hi : e.integral := h₀.symm ▸ RationalChange.integral_comp hD (V.transportChange_integral γ)
  have hie (u v : Vec 2) : pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q x) u v := by
    rw [h₀,RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,D.e.pushPairing_isometry]
    exact V.transportChange_isometry γ u v
  have hB : Polarized V.weight V.label Q (e.l * V.H x x) :=
    (V.referenceLattice z D.e D.integral).polarized_marking (V.mem_connectedPatch x)
  have hB' := hB
  rw [h.1] at hB'
  have hk := preserves_pairing hB' hif
  have hC := hB.of_rational_isometry hB f hk
  refine ⟨f*e,RationalChange.integral_comp hf hi,?_,?_,?_⟩
  · intro u v
    rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hk,hie]
  · rwa [RationalChange.mul_l,mul_assoc]
  have hh (p : ℤ) : piece V.label (f.l * (e.l * V.H x x)) p = piece label (f.l * splitting (U.value x x)) p := by
    simp only [piece,columnSpace_mul]
    exact congrArg (fun A : Set (Vec 2) => f.l.mulVec '' A) (he x p)
  rwa [RationalChange.mul_l,mul_assoc,h.1,grade_of_pieces hC.basis hF.basis hh]

end
end ZilberPink.Legendre.CM
