import ZilberPink.GradingProjectorAction
import ZilberPink.MatchingLieCentral
import ZilberPink.GOTransport

/-!
# The complement of an invariant axis

A rational axis invariant under the Hodge tori on a dominant
germ has a complementary projection commuting with the entire
generic group. The complementary projection kills precisely
the given axis.
-/

namespace ZilberPink.Coordinates.CoupledLie

open Set Function Matrix MatrixWords
noncomputable section

variable {n : ℕ} {U : Submodule ℂ (Vec n)}

structure Complement (U : Submodule ℂ (Vec n)) where
  val : Mat n
  rational : ∀ σ : ℂ ≃+* ℂ, val.map σ = val
  kills : ∀ x ∈ U, val.mulVec x = 0
  diff : ∀ x, x - val.mulVec x ∈ U

theorem Complement.idempotent (P : Complement U) : P.val * P.val = P.val := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have h := P.kills _ (P.diff v)
  rw [mulVec_sub,mulVec_mulVec,sub_eq_zero] at h
  exact h.symm

private theorem commutes_point {w : ℤ} {a : Fin n → ℤ} {B P : Mat n}
    (hb : B.det ≠ 0) (hr : ∀ σ : ℂ ≃+* ℂ, P.map σ = P)
    (ht : ∀ t ≠ 0, Commute P (torusOperator w a B t)) :
    ∀ T ∈ pointGroup w a B, Commute P T := by
  let S := {T : Mat n | Commute T P}
  have hG : RationalGroup (frameClosure S) := by
    apply RegularHom.rational_closure
    · exact Commute.one_left _
    · exact fun _ hA _ hC => hA.mul_left hC
    intro σ A hA
    have h := congrArg (fun X : Mat n => X.map σ) hA.eq
    simpa only [Matrix.map_mul,hr] using h
  have h : hodgeTorus w a B ⊆ frameClosure S := by
    intro A hA
    refine ⟨torus_invertible w a B hb hA,subset_affine _ ?_⟩
    obtain ⟨z,hz,he⟩ := hA
    rw [(torusOperator_iff w a B hb z _).mpr he]
    exact (ht z hz).symm
  intro T hT
  exact (Arithmetic.commutes_on_span P (s:=S) (fun _ h => h)
    (affine_mem_span (pointGroup_le _ _ _ hG h hT).2)).symm

theorem exists_complement {A B : ModelObj} (V : Variation B.M n) (hw : V.weight = 0)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f)
    (x : A.X) (U : Submodule ℂ (Vec n)) (hu : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U)
    (hn : A.M.Near x fun y => ∀ z ≠ 0, MapsTo (torusOperator 0 V.label (V.H (f x) (f y)) z).mulVec U U) :
    ∃ P : Complement U, ∀ T ∈ V.genericGroup (f x), Commute P.val T := by
  let W := V.pullback hf
  have hv {y : A.X} (hy : y ∈ W.patch x) : Polarized 0 V.label (V.Q (f x)) (V.H (f x) (f y)) :=
    hw ▸ V.polarized _ _ hy
  obtain ⟨R,_⟩ := GradingProjector.exists_projector (hv (W.covers x)) U hu hn.self
  have hg : W.GroupGerm (whole A.X) x {T | Commute R.val T} x := by
    apply ((W.openPatch x x (W.covers x)).and hn).mono
    rintro y ⟨hy,hz⟩ _
    obtain ⟨S,hS⟩ := GradingProjector.exists_projector (hv hy) U hu hz
    refine ⟨hy,?_⟩
    change ∀ T ∈ pointGroup V.weight V.label (V.H (f x) (f y)), Commute R.val T
    rw [hw,R.unique S (hv hy)]
    exact commutes_point (hv hy).basis S.rational hS
  have h := W.genericGroup_subset_of_germ A.smooth hg
  rw [show W.genericGroup x = V.genericGroup (f x) from V.pullback_genericGroup hf B.smooth A.smooth hd x] at h
  refine ⟨⟨1-R.val,?_,?_,?_⟩,fun T hT => (Commute.one_left T).sub_left (h hT)⟩
  · intro σ
    rw [Matrix.map_sub _ σ.map_sub,Matrix.map_one _ σ.map_zero σ.map_one,R.rational]
  · intro v hv'
    rw [sub_mulVec,one_mulVec,R.fixes _ hv',sub_self]
  intro v
  rw [sub_mulVec,one_mulVec,sub_sub_cancel]
  exact R.lands v

end
end ZilberPink.Coordinates.CoupledLie
