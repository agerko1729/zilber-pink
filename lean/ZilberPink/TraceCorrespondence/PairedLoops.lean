import ZilberPink.TraceCorrespondence.Components
import ZilberPink.RiemannArithmeticProfinite
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Paired loops on the simple-root locus of a plane correspondence
-/

namespace ZilberPink.RiemannCover
open PathCover MvPolynomial
noncomputable section

variable {P Q : Finset ℂ} {x : punctured P} {y : punctured Q}

def Paired (q : MvPolynomial (Fin 2) ℂ) (g : Loops x) (w : Loops y) : Prop :=
  ∃ (γ : Path x x) (δ : Path y y),
    FundamentalGroup.fromPath (.mk γ) = g ∧ FundamentalGroup.fromPath (.mk δ) = w ∧
    ∀ t, eval ![(γ t).val,(δ t).val] q = 0 ∧ eval ![(γ t).val,(δ t).val] (pderiv 1 q) ≠ 0

/-- Retain the relation by taking the closure in the product. -/
def ClosedPairs (q : MvPolynomial (Fin 2) ℂ) (x : punctured P) (y : punctured Q) :
    Set (Completed x × Completed y) :=
  closure {z | ∃ g w, Paired q g w ∧ z = (Trace.eta _ g,Trace.eta _ w)}

end
end ZilberPink.RiemannCover

/-!
## Simultaneous turns at paired loops
-/

namespace ZilberPink.RiemannCover.Model
open PathCover MvPolynomial Set Function
noncomputable section

variable {P Q : Finset ℂ} {n m : ℕ} (M : Model P n) (N : Model Q m)
    {x : punctured P} {y : punctured Q}

private def up (u : M.layer x) (γ : Path x x) :
    Path u.val (M.permutes x (.fromPath (.mk γ)) u).val :=
  ⟨M.S.cover.liftPath γ u.val (γ.source.trans u.property.symm), M.S.cover.liftPath_zero .., rfl⟩

private theorem up_eq (u : M.layer x) (γ : Path x x) (i : unitInterval) :
    M.π (up M u γ i) = γ i := congrFun (M.S.cover.liftPath_lifts γ u.val (γ.source.trans u.property.symm)) i

private def down {u v : M.layer x} (γ : Path u.val v.val) : Path x x :=
  (γ.map M.S.cover.continuous).cast u.property.symm v.property.symm

private theorem down_turn {u v : M.layer x} (γ : Path u.val v.val) :
    M.permutes x (.fromPath (.mk (down M γ))) u = v := by
  apply Subtype.ext
  have h : γ.toContinuousMap = M.S.cover.liftPath (down M γ) u.val
      ((down M γ).source.trans u.property.symm) :=
    (M.S.cover.eq_liftPath_iff' _).mpr ⟨rfl,γ.source⟩
  exact (DFunLike.congr_fun h.symm 1).trans γ.target

variable (q : MvPolynomial (Fin 2) ℂ)

theorem paired_iff_joined (u u' : M.layer x) (v v' : N.layer y) :
    (∃ g w, Paired q g w ∧ M.permutes x g u = u' ∧ N.permutes y w v = v') ↔
      JoinedIn (M.pairLocus N q \ M.pairLocus N (pderiv 1 q)) (u.val,v.val) (u'.val,v'.val) := by
  constructor
  · rintro ⟨_,_,⟨γ,δ,rfl,rfl,h⟩,rfl,rfl⟩
    refine ⟨(up M u γ).prod (up N v δ),fun i => ?_⟩
    change eval ![(M.π (up M u γ i)).val,(N.π (up N v δ i)).val] q = 0 ∧
      eval ![(M.π (up M u γ i)).val,(N.π (up N v δ i)).val] (pderiv 1 q) ≠ 0
    rw [up_eq,up_eq]
    exact h i
  rintro ⟨γ,hγ⟩
  let a : Path u.val u'.val := γ.map continuous_fst
  let b : Path v.val v'.val := γ.map continuous_snd
  exact ⟨_,_,⟨down M a,down N b,rfl,rfl,hγ⟩,down_turn M a,down_turn N b⟩

end
end ZilberPink.RiemannCover.Model

/-! # Detecting a profinite neighborhood on one pointed cover -/

namespace ZilberPink.RiemannCover

open PathCover Trace Filter Set
open scoped Topology

/-- Agreement at a single point of a connected finite cover forces
the completed image of an ordinary loop into the given neighborhood. -/
theorem exists_turn_nbhd {P : Finset ℂ} {x : punctured P} (a : Completed x)
    {U : Set (Completed x)} (hU : U ∈ 𝓝 a) :
    ∃ (n : ℕ) (M : Model P n) (t : M.layer x), M.HasConjugates ∧ PathConnectedSpace M.Ω ∧
      ∀ g : Loops x, M.permutes x g t = M.turn x a t → eta _ g ∈ U := by
  obtain ⟨V, hV, ho, ha⟩ := mem_nhds_iff.mp hU
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (continuous_const.mul continuous_id : Continuous (fun z => a*z)))
    (show a*1 ∈ V from (mul_one a).symm ▸ ha)
  let ρ := QuotientGroup.mk' K.toSubgroup
  haveI : DiscreteTopology (Completed x ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  haveI : Finite (Completed x ⧸ K.toSubgroup) := inferInstanceAs (Finite (Completed x ⧸ K.toOpenSubgroup.toSubgroup))
  let f := ρ.comp (eta _)
  haveI := Subgroup.finiteIndex_ker f
  obtain ⟨n, M, t, hM, hc, he⟩ := Presentations.realize (enough P) x (FiniteIndexNormalSubgroup.ofSubgroup f.ker)
  have ht := (M.continuous_turn x t).continuousAt.eventually ((isOpen_discrete {M.turn x a t}).eventually_mem rfl)
  have hr := (show Continuous ρ from QuotientGroup.continuous_mk).continuousAt.eventually
    ((isOpen_discrete {ρ a}).eventually_mem rfl)
  obtain ⟨_, ⟨hw, hw'⟩, ⟨w, rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta (Loops x) a) _ (ht.and hr)
  change M.turn x (eta _ w) t = M.turn x a t at hw
  rw [M.turn_eta] at hw
  refine ⟨n, M, t, hM, hc, fun g hg => hV ?_⟩
  have h := (he w g).mp (hw.trans hg.symm)
  change (w : Loops x ⧸ f.ker) = g at h
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  have h' : ρ a = ρ (eta _ g) := hw'.symm.trans h
  have hv := hK (QuotientGroup.eq.mp h')
  change a * (a⁻¹ * eta _ g) ∈ V at hv
  rwa [mul_inv_cancel_left] at hv

end ZilberPink.RiemannCover

/-!
## Invariance of the closure of paired loops

Test a product neighborhood with one connected finite cover on
each side. Pull the covers back by the inverse automorphism,
lift an ordinary pair, then find new paths on the target covers.
Only the two endpoints of the turns must agree.
-/

namespace ZilberPink.RiemannCover
open PathCover Set Filter MvPolynomial
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ}

theorem paired_invariant (q : MvPolynomial (Fin 2) ℂ) {x : punctured P} {y : punctured Q}
    (σ : baseAut x) (τ : baseAut y) (he : σ.val = τ.val) (hf : q.map σ.val.toRingHom = q) :
    MapsTo (Prod.map (profiniteAction x σ) (profiniteAction y τ)) (ClosedPairs q x y) (ClosedPairs q x y) := by
  have hd : (pderiv 1 q).map σ.val.toRingHom = pderiv 1 q := by
    rw [← pderiv_map,hf]
  let f := Prod.map (profiniteAction x σ) (profiniteAction y τ)
  have hc : Continuous f := (continuous_profiniteAction x σ).prodMap (continuous_profiniteAction y τ)
  change ClosedPairs q x y ⊆ f ⁻¹' ClosedPairs q x y
  refine closure_minimal ?_ (isClosed_closure.preimage hc)
  rintro _ ⟨g,w,hgw,rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨n,M,u,hM,pcM,hmu⟩ := exists_turn_nbhd _ hU
  obtain ⟨m,N,v,hN,pcN,hnv⟩ := exists_turn_nbhd _ hV
  letI := pcM
  letI := pcN
  obtain ⟨S,hS⟩ := hM (σ⁻¹).val (σ⁻¹).property.2
  obtain ⟨T,hT⟩ := hN (τ⁻¹).val (τ⁻¹).property.2
  obtain ⟨σ,hσ⟩ := σ
  obtain ⟨τ,hτ⟩ := τ
  change σ = τ at he
  subst τ
  let s : S.Conjugate σ M := hS.symm
  let t : T.Conjugate σ N := hT.symm
  obtain ⟨a,rfl⟩ := s.lift_surjective hσ.1 u
  obtain ⟨b,rfl⟩ := t.lift_surjective hτ.1 v
  have h := (S.paired_iff_joined T q a _ b _).mp ⟨g,w,hgw,rfl,rfl⟩
  have hj := Model.joined_pair s t hf hd h
  obtain ⟨g',w',hp,ha,hb⟩ := (M.paired_iff_joined N q (s.lift hσ.1 a) (s.lift hσ.1 (S.permutes x g a))
    (t.lift hτ.1 b) (t.lift hτ.1 (T.permutes y w b))).mpr hj
  have hx := matches_profiniteAction x ⟨σ,hσ⟩ (Trace.eta _ g) n S M s a
  have hy := matches_profiniteAction y ⟨σ,hτ⟩ (Trace.eta _ w) m T N t b
  rw [S.turn_eta] at hx
  rw [T.turn_eta] at hy
  exact ⟨(Trace.eta _ g',Trace.eta _ w'), hsub ⟨hmu _ (ha.trans hx),hnv _ (hb.trans hy)⟩,g',w',hp,rfl⟩

end
end ZilberPink.RiemannCover
