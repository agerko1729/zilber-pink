import ZilberPink.ArithmeticJets.Circuits
import ZilberPink.FrameConjugateModel
import ZilberPink.RiemannArithmeticProfinite
import ZilberPink.ArithmeticLineAction
import ZilberPink.LevelReturnMatrices
import ZilberPink.ScalarOrbitDyadic
import ZilberPink.ArithmeticJets.Programs

/-!
# Monodromy at the conjugate marked lift

When the base point is fixed and the puncture set is preserved,
reading a loop on the conjugate cover amounts to pulling its
profinite class back by the inverse field action.
-/

namespace ZilberPink.ArithmeticFrame.Deck

open RiemannCover PathCover FrameConjugate Trace
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M N : Model P n} {G : Type} [Group G]
    (D : Deck M G) {z : punctured P} (x : M.layer z)

/-- Allow the deck labels to be read in another space, for instance
by the inclusion of a finite monodromy image into a matrix group. -/
theorem crossing_profinite_map {B : Type} [TopologicalSpace B] [T2Space B]
    (f : G → B) (R : Completed z → B) (hR : Continuous R)
    (hx : ∀ a : Loops z, f (D.crossing a.toPath x x) = R (eta _ a))
    (σ : baseAut z) (c : M.Conjugate σ.val N) (a : Loops z) :
    f ((deck c D).crossing a.toPath (c.lift σ.property.1 x) (c.lift σ.property.1 x)) =
      R ((profiniteAction z σ).symm (eta _ a)) := by
  let g (y : M.layer z) := (D.transitive x.val y.val (x.property.trans y.property.symm)).choose⁻¹
  have hg (y : M.layer z) : y.val = D.act (g y)⁻¹ x.val := by
    dsimp only [g]
    rw [inv_inv]
    exact (D.transitive _ _ (x.property.trans y.property.symm)).choose_spec.symm
  have he : (fun t => f (g (M.turn z t x))) = R := by
    apply (dense_eta (Loops z)).equalizer
      ((continuous_of_discreteTopology (f := fun y => f (g y))).comp (M.continuous_turn z x)) hR
    funext b
    change f (g (M.turn z (eta _ b) x)) = R (eta _ b)
    rw [M.turn_eta,← hx b,D.crossing_loop x b (hg _)]
  let t := (profiniteAction z σ).symm (eta _ a)
  have hm := matches_profiniteAction z σ t n M N c x
  rw [show profiniteAction z σ t = eta _ a from (profiniteAction z σ).apply_symm_apply _,N.turn_eta] at hm
  have hl : (N.permutes z a (c.lift σ.property.1 x)).val =
      (deck c D).act (g (M.turn z t x))⁻¹ (c.lift σ.property.1 x).val := by
    rw [← hm]
    change c.map (M.turn z t x).val = ((D.arrow _).conjugate c c).map (c.map x.val)
    rw [Arrow.conjugate_map]
    exact congrArg c.map (hg _)
  rw [(deck c D).crossing_loop _ a hl]
  exact congrFun he t

theorem crossing_profinite [TopologicalSpace G] [T2Space G] (R : Completed z →* G)
    (hR : Continuous R) (hx : ∀ a, (M.permutes z a x).val = D.act (R (eta _ a))⁻¹ x.val)
    (σ : baseAut z) (c : M.Conjugate σ.val N) (a : Loops z) :
    (deck c D).crossing a.toPath (c.lift σ.property.1 x) (c.lift σ.property.1 x) =
      R ((profiniteAction z σ).symm (eta _ a)) :=
  D.crossing_profinite_map x id R hR (fun b => D.crossing_loop x b (hx b)) σ c a

/-- The covering may realize just the image of the finite-level
representation. The conclusion gives the label in the ambient group. -/
theorem crossing_profinite_range {B : Type} [Group B] [TopologicalSpace B] [T2Space B]
    (R : Completed z →* B) (hR : Continuous R) (D : Deck M (R.comp (eta _)).range)
    (hx : ∀ a, (M.permutes z a x).val = D.act ((R.comp (eta _)).rangeRestrict a)⁻¹ x.val)
    (σ : baseAut z) (c : M.Conjugate σ.val N) (a : Loops z) :
    ((deck c D).crossing a.toPath (c.lift σ.property.1 x) (c.lift σ.property.1 x)).val =
      R ((profiniteAction z σ).symm (eta _ a)) :=
  D.crossing_profinite_map x Subtype.val R hR (fun b => congrArg Subtype.val (D.crossing_loop x b (hx b))) σ c a

end
end ZilberPink.ArithmeticFrame.Deck

/-!
## The dyadic residue of a marked loop

For any integral representation of the loop group of the affine
line model, the trace of the finite matrix labeling the conjugate
loop is the entry of the scalar orbit table at the inverse automorphism.
-/

namespace ZilberPink.Coordinates.AffineLine

open RiemannCover ArithmeticFrame FrameConjugate Trace
noncomputable section
variable {P : Finset ℂ} {n r : ℕ} {M N : Model P n} (x : Space P)
    (ρ : (model P).Loops x →* Matrix (Fin r) (Fin r) ℤ) (m : ℕ)

/-- The completed integral system reduced modulo a power of two
and written on the punctured plane. -/
def planeLevel : Completed (planePoint x) →* (Matrix (Fin r) (Fin r) (ZMod (2^m)))ˣ :=
  (LevelReturn.matrices ρ m).comp (planeEquiv x).symm.toMonoidHom

theorem planeLevel_eta (a : (model P).Loops x) :
    (planeLevel x ρ m (eta _ (planeLoops x a))).val = (ρ a).map (Int.castRingHom (ZMod (2^m))) := by
  have he : planeEquiv x (eta _ a) = eta _ (planeLoops x a) := completedMap_eta _ _
  change (LevelReturn.matrices ρ m ((planeEquiv x).symm _)).val = _
  rw [← he,MulEquiv.symm_apply_apply,LevelReturn.matrices_eta]

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hx : IsAlgebraic ℚ (planePoint x).val)
  (D : Deck M ((planeLevel x ρ m).comp (eta _)).range) (y : M.layer (planePoint x))
  (hy : ∀ a, (M.permutes _ a y).val = D.act (((planeLevel x ρ m).comp (eta _)).rangeRestrict a)⁻¹ y.val)
  (g : galoisGroup (planePoint x)) (σ : baseAut (planePoint x)) (hσ : Extends σ.val g.val)
  (c : M.Conjugate σ.val N) (a : (model P).Loops x)

include hy hσ in
theorem planeLevel_crossing :
    ((deck c D).crossing (planeLoops x a).toPath (c.lift σ.property.1 y) (c.lift σ.property.1 y)).val =
      LevelReturn.matrices ρ m (galoisAction hP hx g⁻¹ (eta _ a)) := by
  have hc : Continuous (planeLevel x ρ m) :=
    (LevelReturn.matrices_continuous ρ m).comp (planeEquiv_symm_continuous x)
  rw [Deck.crossing_profinite_range y _ hc D hy σ c]
  have he : planeEquiv x (eta _ a) = eta _ (planeLoops x a) := completedMap_eta _ _
  have ht := galoisAction_plane hP hx g⁻¹ (eta _ a)
  rw [he,map_inv (RiemannCover.galoisAction hP hx),RiemannCover.galoisAction_eq hP hx g σ hσ] at ht
  change LevelReturn.matrices ρ m ((planeEquiv x).symm _) = _
  exact congrArg (LevelReturn.matrices ρ m) ((planeEquiv x).symm_apply_eq.mpr ht.symm)

include hy hσ in
theorem planeLevel_trace :
    ((deck c D).crossing (planeLoops x a).toPath (c.lift σ.property.1 y) (c.lift σ.property.1 y)).val.val.trace =
      ScalarOrbit.completed (galoisAction hP hx) ρ m g⁻¹ a := by
  rw [planeLevel_crossing x ρ m hP hx D y hy g σ hσ c a]
  exact (map_sum (red m) (fun i => completedMatrices ρ (galoisAction hP hx g⁻¹ (eta _ a)) i i) Finset.univ).symm

/-- The marked row of a pointed system can read the trace of a
different representation. In particular this applies to the basis of
the integral monodromy order containing its identity element. -/
theorem planeLevel_pointed_trace {s : ℕ} (X : Pointed ((model P).Loops x) (Fin s) ℤ)
    (e : Fin s) (hX : ∀ a, coefficient X e a = (ρ a).trace)
    (D : Deck M ((planeLevel x X.P m).comp (eta _)).range)
    (hy : ∀ a, (M.permutes _ a y).val = D.act (((planeLevel x X.P m).comp (eta _)).rangeRestrict a)⁻¹ y.val)
    (hσ : Extends σ.val g.val) :
    let T := ((deck c D).crossing (planeLoops x a).toPath (c.lift σ.property.1 y) (c.lift σ.property.1 y)).val.val
    (∑ i, (X.row i : ZMod (2^m)) * T i e) = ScalarOrbit.completed (galoisAction hP hx) ρ m g⁻¹ a := by
  have he : (fun u => ∑ i, (X.row i : ℤ_[2]) * completedMatrices X.P u i e) = dyadicCharacter ρ := by
    refine (dense_eta _).equalizer
      (continuous_finsetSum _ fun i _ => continuous_const.mul ((completedMatrices_continuous X.P).matrix_elem i e))
      (dyadicCharacter_continuous ρ) ?_
    funext u
    change (∑ i, (X.row i : ℤ_[2]) * completedMatrices X.P (eta _ u) i e) = dyadicCharacter ρ (eta _ u)
    rw [completedMatrices_eta,dyadicCharacter_eta,← hX]
    change (∑ i, (X.row i : ℤ_[2]) * (X.P u i e : ℤ_[2])) = (↑(∑ i, X.row i * X.P u i e) : ℤ_[2])
    simp only [Int.cast_sum,Int.cast_mul]
  rw [planeLevel_crossing x X.P m hP hx D y hy g σ hσ c a]
  let u := galoisAction hP hx g⁻¹ (eta _ a)
  change (∑ i, (X.row i : ZMod (2^m)) * red m (completedMatrices X.P u i e)) = red m (dyadicCharacter ρ u)
  simpa only [map_sum,map_mul,map_intCast] using congrArg (red m) (congrFun he u)

end
end ZilberPink.Coordinates.AffineLine

namespace ZilberPink.Coordinates.AffineLine
open CauchyGate ArithmeticFrame RiemannCover PathCover Energy.Characters FrameTaylor Trace
noncomputable section
variable {P T : Finset ℂ} {F : Type} [Finite F]

private theorem field_lifts (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (ht : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ (K : FieldOfConstants) (_ : NumberField K) (p t : Finset K),
      (∀ z ∈ P, ∃ a ∈ p, (a:ℂ) = z) ∧ (∀ z ∈ T, ∃ a ∈ t, (a:ℂ) = z) := by
  classical
  obtain ⟨K,hK,_,_,_,_,h⟩ := Separation.clear_finite (P ∪ T)
    (fun z hz => (Finset.mem_union.mp hz).elim (hp z) (ht z))
  let e := algebraMap K ℂ
  let lift (S : Finset ℂ) := S.preimage e e.injective.injOn
  have hu (S : Finset ℂ) (hS : S ⊆ P ∪ T) (z : ℂ) (hz : z ∈ S) :
      ∃ a ∈ lift S, (a:ℂ) = z := by
    obtain ⟨a,rfl,_,_⟩ := h z (hS hz)
    exact ⟨a,Finset.mem_preimage.mpr hz,rfl⟩
  exact ⟨K,hK,lift P,lift T,hu _ Finset.subset_union_left,hu _ Finset.subset_union_right⟩

private theorem fixed_words (X : Plane) (g : F → X.G) (hx : IsAlgebraic ℚ X.w.val) :
    ∃ (U : Set ℂ) (δ : ℝ) (m b : ℕ) (T : Finset ℂ) (s : F → List ℂ),
      0 < δ ∧ 0 < m ∧ X.w.val ∈ U ∧ ShortTransport X.P U δ m ∧
      (∀ z ∈ T, IsAlgebraic ℚ z) ∧ (T : Set ℂ) ⊆ punctured X.P ∧ X.w.val ∈ T ∧
      (∀ i z, z ∈ s i → z ∈ Precision.Gaussian.field ∧ z ∈ T) ∧
      (∀ i, (s i).length ≤ b) ∧ ∀ i, Itinerary U (δ/2) (s i) (g i).toPath := by
  classical
  letI := Fintype.ofFinite F
  obtain ⟨U,ε,δ,m,s,_,hε,hδ,hm,hs,he⟩ := nearby_itineraries X g
  obtain ⟨hu,hb,hT,hi⟩ := he X (Change.refl X) (by simpa [Change.refl] using fun _ : ℂ => hε)
  rw [Change.loops_refl] at hi
  let T := insert X.w.val (Finset.univ.biUnion fun i => (s i).toFinset)
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun i => (s i).length)).bddAbove
  have ht (z : ℂ) (hz : z ∈ T) : IsAlgebraic ℚ z ∧ z ∈ U := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨hx,hb⟩
    obtain ⟨i,_,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h,h'⟩ := hs i z (List.mem_toFinset.mp hz)
    let a : Precision.Gaussian.field := ⟨z,h⟩
    exact ⟨IsAlgebraic.algHom (algebraMap Precision.Gaussian.field ℂ).toRatAlgHom
      (Algebra.IsAlgebraic.isAlgebraic a),h'⟩
  refine ⟨U,δ,m,b,T,s,hδ,hm,hb,hT,fun z hz => (ht z hz).1,fun z hz => hu (ht z hz).2,
    Finset.mem_insert_self ..,fun i z hz => ⟨(hs i z hz).1,?_⟩,fun i => hb' ⟨i,rfl⟩,hi⟩
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hz⟩)

/-- Realize a fixed list of words at every dyadic level of an integral
pointed system. At every oriented Galois embedding of the marked plane,
the marked-column readings recover the corresponding residue
of the original integral character. No comparison of the residues at
different embeddings is assumed or deduced. -/
theorem trace_programs (x : Space P) (hP : ∀ z ∈ P, IsAlgebraic ℚ z)
    (hx : IsAlgebraic ℚ (planePoint x).val) (w : F → (model P).Loops x) :
    ∃ (K : FieldOfConstants) (_ : NumberField K) (p t : Finset K) (δ : ℝ) (m b : ℕ),
      0 < δ ∧ 0 < m ∧ ∀ {r s : ℕ} (ρ : (model P).Loops x →* Matrix (Fin r) (Fin r) ℤ)
        (X : Pointed ((model P).Loops x) (Fin s) ℤ) (e : Fin s),
        (∀ a, coefficient X e a = (ρ a).trace) → ∀ l : ℕ, 0 < l →
        let R := (planeLevel x X.P l).comp (eta _)
        ∃ (n : ℕ) (M : Model P n) (_ : PathConnectedSpace M.Ω) (h : M.IsArithmetic)
          (D : Deck M R.range) (y : M.layer (planePoint x)) (A : Frame D h)
          (v : F → List M.Ω),
          Program.Estimates A y.val v δ m b p t (JetBound.levelCost s l) ∧
          ∀ (g : galoisGroup (planePoint x)) (σ : baseAut (planePoint x)),
            Extends σ.val g.val → σ.val Complex.I = Complex.I →
            ∃ u : Reading M y.val v δ m, u.σ = σ.val ∧ ∀ f,
              (u.label D f).val = LevelReturn.matrices X.P l (galoisAction hP hx g⁻¹ (eta _ (w f))) ∧
              (∑ i, (X.row i : ZMod (2^l)) * (u.label D f).val.val i e) =
                ScalarOrbit.completed (galoisAction hP hx) ρ l g⁻¹ (w f) := by
  let Y : Plane := ⟨P,planePoint x⟩
  let a : F → Y.G := fun f => planeLoops x (w f)
  obtain ⟨U,δ,m,b,T,z,hδ,hm,hbase,hshort,hT,hU,hxT,hz,hb,hwords⟩ := fixed_words Y a hx
  obtain ⟨K,hK,p,t,hp,ht⟩ := field_lifts hP hT
  haveI := hK
  refine ⟨K,hK,p,t,δ,m,b,hδ,hm,?_⟩
  intro r s ρ X e hX l hl R
  obtain ⟨n,M,hc,h,D,y,A,v,_,hy,_,hv,he⟩ :=
    Program.exists_programs p t hp ht hU (planePoint x) hxT z hz hb hl R
  haveI := hc
  refine ⟨n,M,hc,h,D,y,A,v,he δ hδ.le m,?_⟩
  intro g σ hσ hi
  obtain ⟨N,c⟩ := FrameConjugate.exists_model M σ.val σ.property.2
  have hcenter : σ.val (M.π y.val).val = Y.w.val := by rw [y.property]; exact σ.property.1
  let u := Reading.ofItinerary (x:=y.val) (fun f z h => (hz f z h).1) hv σ.val hi Y c hcenter
    hbase hshort a hwords
  refine ⟨u,rfl,fun f => ?_⟩
  exact ⟨planeLevel_crossing x X.P l hP hx D y hy g σ hσ c (w f),
    planeLevel_pointed_trace x ρ l hP hx y g σ c (w f) X e hX D hy hσ⟩

end
end ZilberPink.Coordinates.AffineLine
