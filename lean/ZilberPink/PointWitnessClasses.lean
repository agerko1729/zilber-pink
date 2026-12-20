import ZilberPink.PointWitnessGerm

/-!
# Closed loci of bounded tensors with nongeneric Hodge classes

The group in the reference lattice is fixed. Transitions must
normalize it. This holds after choosing based markings, including
when the original patches are disconnected.
-/

namespace ZilberPink.Coordinates.PointWitness

open Set Tensor Twist PointSeparator
noncomputable section
variable {S : ModelObj} {r m k K : ℕ} {v : Word r m k → ℂ}

theorem change_ne (e : RationalChange r) (hn : v ≠ 0) : (rho m k e.l).mulVec v ≠ 0 := by
  intro h
  have he := congrArg (rho m k e.v).mulVec h
  rw [Matrix.mulVec_mulVec,← rho_mul,e.vl,rho_one,Matrix.one_mulVec,Matrix.mulVec_zero] at he
  exact hn he

variable (W : Variation S.M r) (G : Set (Mat r))

def selection (m k K : ℕ) : Set ((W.tensorVariation m k).BoundedClass K) :=
  {t | ∃ (p : ℤ) (v : Word r m k → ℂ), IntegralVec v ∧ v ≠ 0 ∧ HomogeneousWeight W.weight p v ∧
    Supported W.weight v ∧ proj m k W.weight v = t.v ∧ ¬G ⊆ stabilizer v}

def extra (m k K : ℕ) : Set S.X := Variation.BoundedClass.x '' selection W G m k K

def Normalizes : Prop :=
  ∀ (x i j : S.X) (hi : x ∈ W.patch i) (hj : x ∈ W.patch j), MapsTo (W.transition hi hj).act G G

theorem selection_step (h : Normalizes W G) (u t : (W.tensorVariation m k).BoundedClass K)
    (he : (W.tensorVariation m k).ClassStep K u t) (hu : u ∈ selection W G m k K) :
    t ∈ selection W G m k K := by
  obtain ⟨p,v,hi,hn,hp,hs,hv,hg⟩ := hu
  rcases he with ⟨_,ht⟩ | ⟨hx,ht⟩
  · exact ⟨p,v,hi,hn,hp,hs,hv.trans ht,hg⟩
  have hj : u.x ∈ W.patch t.chart := hx.symm ▸ t.mem
  let e := W.transition hj u.mem
  refine ⟨p,(rho m k e.l).mulVec v,hi.mulVec (rho_integral _ _ (W.transition_integral hj u.mem).1),
    change_ne e hn,hp.mulVec _,supported_mulVec _ hs,?_,?_⟩
  · rw [← rep_mulVec,hv]
    change (rep m k W.weight ((W.change t.chart u.chart u.x).map (Int.castRingHom ℂ))).mulVec u.v = _
    rw [← map_liftRep]
    exact ht
  exact fun hh => hg fun T hT => (stabilizer_change e T).mp (hh (h _ _ _ hj u.mem hT))

theorem isClosed_extra (h : Normalizes W G) (m k K : ℕ) : IsClosed (extra W G m k K) :=
  ((W.tensorVariation m k).hasBoundedComponents S.smooth rfl).isClosed_image _ (selection_step W G h)

theorem notMem_extra (h : Normalizes W G) {x : S.X} (hx : G ⊆ W.markedGroup x x) :
    x ∉ extra W G m k K := by
  rintro ⟨u,⟨p,v,hi,hn,hp,hs,hv,hg⟩,rfl⟩
  have hB := W.polarized u.chart u.x u.mem
  have hb : Balanced W.weight W.label (W.H u.chart u.x) v :=
    (balanced_iff_piece hB.basis hs).mpr (hv.symm ▸ u.hodge)
  have hG : W.markedGroup u.chart u.x ⊆ stabilizer v :=
    pointGroup_le _ _ _ (rational_stabilizer hi hn) ((torus_iff hB hi hn).mpr ⟨p,hi,hb,hp⟩)
  let e := W.transition (W.covers u.x) u.mem
  have he : e.act '' W.markedGroup u.chart u.x = W.markedGroup u.x u.x :=
    e.pointGroup_eq (W.compatibility _ _ _ (W.covers u.x) u.mem)
  refine hg fun T hT => ?_
  have hh : e.act T ∈ W.markedGroup u.x u.x := hx (h _ _ _ (W.covers u.x) u.mem hT)
  obtain ⟨A,hA,ha⟩ := he.ge hh
  have he' : A = T := Function.LeftInverse.injective e.reverse_act ha
  exact hG (he' ▸ hA)

theorem mem_extra {p : ℤ} {x : S.X} (hv : v ∈ hodgeVectors W.weight W.label (W.H x x) m k p)
    (hn : v ≠ 0) (hg : ¬G ⊆ stabilizer v) (hb : (pair m k (W.Q x) v v).re ≤ K) : x ∈ extra W G m k K := by
  have hB := W.polarized x x (W.covers x)
  have hs := supported_of_balanced hB.basis hv.2.1
  let t : (W.tensorVariation m k).BoundedClass K :=
    { x := x
      chart := x
      mem := W.covers x
      v := proj m k W.weight v
      integral := fun i => hv.1 (idx r m k W.weight i)
      hodge := (balanced_iff_piece hB.basis hs).mp hv.2.1
      bound := (congrArg Complex.re (pairing_proj (W.Q x) hs v)).le.trans hb }
  exact ⟨t,⟨p,v,hv.1,hn,hv.2.2,hs,rfl,hg⟩,rfl⟩

end
end ZilberPink.Coordinates.PointWitness
