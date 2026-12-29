import ZilberPink.HodgeClasses.Components

/-!
# Tensor automorphisms and the point Mumford–Tate group

## Tensor automorphisms in rational frames

Start with the operators of the Deligne torus on a single generator.
Close under sums, tensor products, duals and rational subquotients.
Morphisms are all rational matrices intertwining the torus actions.
We consider complex automorphisms of this concrete fiber functor.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix
noncomputable section
variable {r s t u : ℕ} {A : ℂ → Mat s} {B : ℂ → Mat t}

inductive Generated (U : ℂ → Mat r) : {s : ℕ} → (ℂ → Mat s) → Prop
  | standard : Generated U U
  | unit : Generated U (fun _ => (1 : Mat 1))
  | dual {s : ℕ} {A : ℂ → Mat s} (h : Generated U A) :
      Generated U (fun z => (A z)⁻¹.transpose)
  | plus {s t : ℕ} {A : ℂ → Mat s} {B : ℂ → Mat t}
      (h : Generated U A) (k : Generated U B) :
      Generated U (fun z => HodgeSum.block (A z) (B z))
  | tensor {s t : ℕ} {A : ℂ → Mat s} {B : ℂ → Mat t}
      (h : Generated U A) (k : Generated U B) :
      Generated U (fun z => tensorMatrix (A z) (B z))
  | subquotient {s t : ℕ} {A : ℂ → Mat s} {B : ℂ → Mat t}
      (h : Generated U A) (P : RationalSubquotient s t)
      (he : ∀ z ≠ 0, P.Intertwines (A z) (B z)) : Generated U B

theorem Generated.represents {J : JointFrame r u} (h : Generated J.torus A) :
    J.RepresentsOperators A := by
  induction h with
  | standard => exact J.represents_self
  | unit => exact ⟨_, (TensorExpr.trivial 1).regularHom (rational_torusHull J.torus_ne), fun _ _ => rfl⟩
  | dual _ ih => exact ih.dual
  | plus _ _ ih ik => exact ih.sum ik
  | tensor _ _ ih ik => exact ih.tensor ik
  | subquotient _ P he ih => exact ih.subquotient P he

/-- Complex points of the automorphism group in rational coordinates.
The matrices do not depend on the derivations of membership. -/
structure TensorAut (U : ℂ → Mat r) where
  val : ∀ {s : ℕ} {A : ℂ → Mat s}, Generated U A → Mat s
  invertible : ∀ {s : ℕ} {A : ℂ → Mat s} (h : Generated U A), (val h).det ≠ 0
  unit : val .unit = 1
  tensor : ∀ {s t : ℕ} {A : ℂ → Mat s} {B : ℂ → Mat t}
    (h : Generated U A) (k : Generated U B), val (h.tensor k) = tensorMatrix (val h) (val k)
  natural : ∀ {s t : ℕ} {A : ℂ → Mat s} {B : ℂ → Mat t}
    (h : Generated U A) (k : Generated U B) (P : Matrix (Fin t) (Fin s) ℂ),
    (∀ σ : ℂ ≃+* ℂ, P.map σ = P) → (∀ z ≠ 0, B z * P = P * A z) →
      val k * P = P * val h

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Rational intertwiners on a generated group

The equation for two regular representations to intertwine along
a rational linear map is closed under products, field automorphisms
and Zariski closure in GL.
-/

namespace ZilberPink.Coordinates.HodgeClasses

theorem intertwines_hull {r s t : ℕ} {U : ℂ → Mat r} (hU : ∀ z ≠ 0, (U z).det ≠ 0)
    {S : Mat r → Mat s} {T : Mat r → Mat t}
    (hS : RegularHom (torusHull U) S) (hT : RegularHom (torusHull U) T)
    {P : Matrix (Fin t) (Fin s) ℂ} (hP : ∀ σ : ℂ ≃+* ℂ, P.map σ = P)
    (h : ∀ z ≠ 0, T (U z) * P = P * S (U z)) {X : Mat r} (hX : X ∈ torusHull U) :
    T X * P = P * S X := by
  let K := {A ∈ torusHull U | T A * P = P * S A}
  have hG := rational_torusHull hU
  have hK : RationalGroup (frameClosure K) := by
    apply RegularHom.rational_closure (S := K)
    · exact ⟨hG.one_mem, by rw [hT.one, hS.one, Matrix.one_mul, Matrix.mul_one]⟩
    · rintro A ⟨ha, ea⟩ B ⟨hb, eb⟩
      refine ⟨hG.mul_mem A ha B hb, ?_⟩
      rw [hT.mul A ha B hb, hS.mul A ha B hb, Matrix.mul_assoc, eb,
        ← Matrix.mul_assoc, ea, Matrix.mul_assoc]
    rintro σ A ⟨ha, ea⟩
    refine ⟨hG.map_mem σ ha, ?_⟩
    rw [hT.map σ A ha, hS.map σ A ha, ← hP σ, ← Matrix.map_mul, ← Matrix.map_mul, ea]
  have hx : X ∈ frameClosure K := torusHull_le hK (fun z hz =>
    ⟨hU z hz, MatrixWords.subset_affine K ⟨mem_torusHull U hz, h z hz⟩⟩) hX
  ext i j
  have hl : FrameRegular (fun A => (T A * P) i j) :=
    FrameRegular.sum Finset.univ fun k => (hT.regular i k).mul (FrameRegular.const (P k j))
  have hr : FrameRegular (fun A => (P * S A) i j) :=
    FrameRegular.sum Finset.univ fun k => (FrameRegular.const (P i k)).mul (hS.regular k j)
  have hf : FrameRegular (fun A => (T A * P) i j - (P * S A) i j) := by
    simpa only [sub_eq_add_neg, neg_one_mul] using hl.add ((FrameRegular.const (-1)).mul hr)
  exact sub_eq_zero.mp (hf.zero_of_mem_closure (S := K) (fun _ ha => hG.det_ne ha.1)
    (fun _ ha => by rw [ha.2, sub_self]) hx)

end ZilberPink.Coordinates.HodgeClasses

/-!
## Tensor automorphisms from the rational hull

Rational regular representations agreeing on the torus agree on
the hull. Evaluate any such extension on each generated object.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix
noncomputable section
variable {r s t u : ℕ} {J : JointFrame r u} {A : ℂ → Mat s} {B : ℂ → Mat t}

private def lift (h : Generated J.torus A) : Mat r → Mat s := h.represents.choose

private theorem regular_lift (h : Generated J.torus A) :
    RegularHom (torusHull J.torus) (lift h) :=
  h.represents.choose_spec.1

private theorem lift_torus (h : Generated J.torus A) {z : ℂ} (hz : z ≠ 0) :
    lift h (J.torus z) = A z := h.represents.choose_spec.2 z hz

private theorem lift_eq (h : Generated J.torus A) {T : Mat r → Mat s}
    (ht : RegularHom (torusHull J.torus) T) (he : ∀ z ≠ 0, T (J.torus z) = A z)
    {X : Mat r} (hX : X ∈ torusHull J.torus) : lift h X = T X := by
  have eq := intertwines_hull (P := (1 : Mat s)) J.torus_ne ht (regular_lift h)
    (fun σ => Matrix.map_one _ σ.map_zero σ.map_one)
    (fun z hz => by rw [lift_torus h hz, he z hz, mul_one, one_mul]) hX
  simpa only [mul_one, one_mul] using eq

/-- The action on each object is independent of its construction. -/
def extend {X : Mat r} (hX : X ∈ torusHull J.torus) : TensorAut J.torus where
  val h := lift h X
  invertible h := (regular_lift h).det_ne (rational_torusHull J.torus_ne) hX
  unit := lift_eq .unit ((TensorExpr.trivial 1).regularHom (rational_torusHull J.torus_ne))
    (fun _ _ => rfl) hX
  tensor h k := lift_eq (h.tensor k) ((regular_lift h).tensorMatrix (regular_lift k))
    (fun z hz => by rw [lift_torus h hz, lift_torus k hz]) hX
  natural h k P hP he := intertwines_hull J.torus_ne (regular_lift h) (regular_lift k) hP
    (fun z hz => by rw [lift_torus h hz, lift_torus k hz, he z hz]) hX

theorem extend_standard {X : Mat r} (hX : X ∈ torusHull J.torus) :
    (extend hX).val .standard = X :=
  lift_eq .standard (TensorExpr.standard.regularHom (rational_torusHull J.torus_ne))
    (fun _ _ => rfl) hX

theorem extend_mul {X Y : Mat r} (hX : X ∈ torusHull J.torus) (hY : Y ∈ torusHull J.torus)
    (hXY : X * Y ∈ torusHull J.torus) (h : Generated J.torus A) :
    (extend hXY).val h = (extend hX).val h * (extend hY).val h :=
  (regular_lift h).mul X hX Y hY

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## A tensor automorphism is determined by its value on the generator

Naturality for the two projections determines the sum. Coevaluation
determines the dual. For a subquotient use the subspace as an
intermediate object, with its inclusion and its quotient map.
-/

namespace ZilberPink.Coordinates.HodgeClasses.TensorAut
open Matrix HodgeSum EndHodge
noncomputable section
variable {r s t u : ℕ} {J : JointFrame r u} {A : ℂ → Mat s} {B : ℂ → Mat t}
    (X : TensorAut J.torus) (a : Generated J.torus A) (b : Generated J.torus B)

theorem plus : X.val (a.plus b) = block (X.val a) (X.val b) := by
  have hl := X.natural (a.plus b) a _ (projLeft s t).rational_q (fun z _ => (project_left (A z) (B z)).symm)
  have hr := X.natural (a.plus b) b _ (projRight s t).rational_q (fun z _ => (project_right (A z) (B z)).symm)
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have h₁ := congrArg (fun P => P.mulVec v) (hl.symm.trans (project_left (X.val a) (X.val b)).symm)
  have h₂ := congrArg (fun P => P.mulVec v) (hr.symm.trans (project_right (X.val a) (X.val b)).symm)
  simp only [← mulVec_mulVec, projLeft, projRight, MTQuotient.byIndex_mulVec] at h₁ h₂
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun h₁ i
  | right i => exact congrFun h₂ i

theorem dual : X.val a.dual = (X.val a)⁻¹.transpose := by
  let P : Matrix (Fin (s * s)) (Fin 1) ℂ := fun i _ => pack (1 : Mat s) i
  have hp (σ : ℂ ≃+* ℂ) : P.map σ = P := by
    ext i j
    change σ (pack (1 : Mat s) i) = pack (1 : Mat s) i
    simp only [pack, one_apply]
    split <;> simp
  have hf (C D : Mat s) : tensorMatrix C D * P = P ↔ C * D.transpose = 1 := by
    have he := unpack_mulVec C D.transpose (pack (1 : Mat s))
    rw [unpack_pack, mul_one] at he
    change unpack ((tensorMatrix C D).mulVec (pack 1)) = C * D.transpose at he
    constructor
    · intro hh
      have hv : (tensorMatrix C D).mulVec (pack (1 : Mat s)) = pack 1 :=
        congrArg (fun M => M.col 0) hh
      rw [← he, hv, unpack_pack]
    intro hh
    have hv := congrArg pack (he.trans hh)
    rw [pack_unpack] at hv
    exact Matrix.ext fun i _ => congrFun hv i
  obtain ⟨φ, hφ, ht⟩ := a.represents
  have hd (z : ℂ) (hz : z ≠ 0) : (A z).det ≠ 0 := by
    rw [← ht z hz]
    exact hφ.det_ne (rational_torusHull J.torus_ne) (mem_torusHull _ hz)
  have he := X.natural .unit (a.tensor a.dual) P hp (fun z hz => by
    rw [Matrix.mul_one, hf, transpose_transpose]
    exact (A z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hd z hz)))
  rw [X.tensor a a.dual, X.unit, Matrix.mul_one, hf] at he
  exact congrArg transpose (Matrix.inv_eq_right_inv he).symm

theorem subquotient (P : RationalSubquotient s t) (he : ∀ z ≠ 0, P.Intertwines (A z) (B z)) :
    X.val (a.subquotient P he) = P.induced (X.val a) := by
  let C := fun z => P.restriction.l (A z)
  have hi (z : ℂ) (hz : z ≠ 0) : A z * P.inclusion = P.inclusion * C z := by
    rw [← P.restriction_section]
    exact ((P.intertwines_iff _ _).mp (he z hz)).1
  have hp (z : ℂ) (hz : z ≠ 0) : B z * P.projection = P.projection * C z := by
    rw [← P.quotient_q, ← P.induced_eq (he z hz)]
    exact ((P.intertwines_iff _ _).mp (he z hz)).2.1.symm
  let Q : RationalSubquotient s P.m :=
    ⟨P.m, P.inclusion, 1, P.inj, fun v => ⟨v, one_mulVec _⟩, P.rational_inclusion, by simp⟩
  have c : Generated J.torus C := a.subquotient Q fun z hz =>
    ⟨C z, hi z hz, (one_mul _).trans (mul_one _).symm⟩
  exact (P.induced_eq ⟨X.val c, X.natural c a _ P.rational_inclusion hi,
    (X.natural c (a.subquotient P he) _ P.rational_projection hp).symm⟩).symm

theorem ext_standard {X Y : TensorAut J.torus} (h : X.val .standard = Y.val .standard) : X = Y := by
  have he : @X.val = @Y.val := by
    funext s A a
    induction a with
    | standard => exact h
    | unit => rw [X.unit, Y.unit]
    | dual a ih => rw [X.dual a, Y.dual a, ih]
    | plus a b ih ik => rw [X.plus a b, Y.plus a b, ih, ik]
    | tensor a b ih ik => rw [X.tensor a b, Y.tensor a b, ih, ik]
    | subquotient a P hp ih => rw [X.subquotient a P hp, Y.subquotient a P hp, ih]
  cases X
  cases Y
  cases he
  rfl

end
end ZilberPink.Coordinates.HodgeClasses.TensorAut

/-!
## Evaluation at the generator

Naturality on maps between ordinary powers fixes every rational
mixed tensor of type (0,0). Identify the ordered indices of a
power with the basis indices of an iterated binary product.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set Plucker
noncomputable section
variable {r : ℕ}

private def size (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => r * size r n

private def tuple (r : ℕ) : (n : ℕ) → Fin (size r n) ≃ Index r n
  | 0 => {toFun := fun _ => Fin.elim0, invFun := fun _ => (0 : Fin 1),
          left_inv := fun _ => Subsingleton.elim (α := Fin 1) _ _,
          right_inv := fun _ => Subsingleton.elim _ _}
  | n+1 => (finProdFinEquiv.symm.trans ((Equiv.refl (Fin r)).prodCongr (tuple r n))).trans
      (Fin.consEquiv (fun _ : Fin (n+1) => Fin r))

private def iterate (n : ℕ) (T : Mat r) : Mat (size r n) :=
  (power n T).submatrix (tuple r n) (tuple r n)

private theorem iterate_unit (T : Mat r) : iterate 0 T = 1 := by
  ext i j
  have h : i = j := Subsingleton.elim (α := Fin 1) _ _
  rw [h, Matrix.one_apply_eq]
  simp [iterate, power]

private theorem iterate_step (n : ℕ) (T : Mat r) :
    iterate (n+1) T = tensorMatrix T (iterate n T) := by
  ext i j
  change (∏ l, T (tuple r (n+1) i l) (tuple r (n+1) j l)) = _
  rw [Fin.prod_univ_succ]
  rfl

private theorem generated_power (U : ℂ → Mat r) (n : ℕ) :
    Generated U (fun z => iterate n (U z)) := by
  induction n with
  | zero => simp only [iterate_unit]; exact .unit
  | succ n h => simp only [iterate_step]; exact Generated.standard.tensor h

private theorem val_congr {U : ℂ → Mat r} (x : TensorAut U) {s : ℕ} {A B : ℂ → Mat s}
    (h : Generated U A) (k : Generated U B) (e : A = B) : x.val h = x.val k := by
  subst B
  rfl

private theorem power_val {U : ℂ → Mat r} (x : TensorAut U) (n : ℕ) :
    x.val (generated_power U n) = iterate n (x.val .standard) := by
  induction n with
  | zero =>
    rw [iterate_unit]
    exact (val_congr x (generated_power U 0) .unit (funext fun _ => iterate_unit _)).trans x.unit
  | succ n h =>
    rw [iterate_step]
    have e := val_congr x (generated_power U (n+1)) (Generated.standard.tensor (generated_power U n))
      (funext fun z => iterate_step n (U z))
    exact e.trans ((x.tensor .standard (generated_power U n)).trans (congrArg _ h))

private def array (x : Mixed r) : Matrix (Fin (size r x.p)) (Fin (size r x.q)) ℂ :=
  x.matrix.submatrix (tuple r x.p) (tuple r x.q)

private theorem array_fixed (x : Mixed r) (T : Mat r) :
    iterate x.p T * array x = array x * iterate x.q T ↔ x.FixedBy T := by
  simp only [array, iterate, Matrix.submatrix_mul_equiv]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    obtain ⟨u,rfl⟩ := (tuple r x.p).surjective i
    obtain ⟨v,rfl⟩ := (tuple r x.q).surjective j
    exact congrFun (congrFun h u) v
  · intro h
    rw [h]

theorem TensorAut.fixes {U : ℂ → Mat r} (t : TensorAut U) (x : Mixed r)
    (h : ∀ z ≠ 0, x.FixedBy (U z)) : x.FixedBy (t.val .standard) := by
  have hr (σ : ℂ ≃+* ℂ) : (array x).map σ = array x := by
    ext i j
    exact map_ratCast σ _
  have he := t.natural (generated_power U x.q) (generated_power U x.p) (array x) hr
    (fun z hz => (array_fixed x (U z)).mpr (h z hz))
  rw [power_val, power_val] at he
  exact (array_fixed _ _).mp he

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

theorem TensorAut.mem_pointGroup (t : TensorAut (torusOperator w a F))
    (hF : Polarized w a Q F) : t.val .standard ∈ pointGroup w a F := by
  rw [pointGroup_eq_stabilizer hF]
  exact ⟨t.invertible .standard, fun x hx => t.fixes x
    (fun z hz => (x.isHodge_iff hF.basis).mp hx _ (torusOperator_mem w a F hF.basis hz))⟩

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Three descriptions of the point Mumford–Tate group

We compare complex points. The generator is one pure Hodge
structure over the rationals, with no separately adjoined Tate object.
-/

namespace ZilberPink.Coordinates.HodgeClasses
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {F : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- Evaluation on the original Hodge structure identifies all tensor
automorphisms with the complex points of the rational group. -/
def evaluation (hF : Polarized w a Q F) :
    TensorAut (torusOperator w a F) ≃ ↥(pointGroup w a F) := by
  let J := JointFrame.single w a F hF.basis
  have hg : torusHull J.torus = pointGroup w a F := torusHull_torusOperator w a hF.basis
  let back (X : ↥(pointGroup w a F)) : TensorAut J.torus := extend (J := J) (hg.ge X.property)
  have he (X : ↥(pointGroup w a F)) : (back X).val .standard = X.val := extend_standard _
  exact
    { toFun := fun t => ⟨t.val .standard,t.mem_pointGroup hF⟩
      invFun := back
      left_inv := fun t => TensorAut.ext_standard (J := J) (he _)
      right_inv := fun x => Subtype.ext (he x) }

theorem evaluation_standard (hF : Polarized w a Q F) (t : TensorAut (torusOperator w a F)) :
    (evaluation hF t).val = t.val .standard := rfl

theorem evaluation_mul (hF : Polarized w a Q F) (X Y Z : ↥(pointGroup w a F))
    (hZ : Z.val = X.val * Y.val) {s : ℕ} {A : ℂ → Mat s}
    (h : Generated (torusOperator w a F) A) :
    ((evaluation hF).symm Z).val h =
      ((evaluation hF).symm X).val h * ((evaluation hF).symm Y).val h := by
  let J := JointFrame.single w a F hF.basis
  have hg : torusHull J.torus = pointGroup w a F := torusHull_torusOperator w a hF.basis
  have hx : X.val ∈ torusHull J.torus := hg.ge X.property
  have hy : Y.val ∈ torusHull J.torus := hg.ge Y.property
  have hz : Z.val ∈ torusHull J.torus := hg.ge Z.property
  change (extend hz).val h = (extend hx).val h * (extend hy).val h
  rcases Z with ⟨z,hz'⟩
  change z = _ at hZ
  subst z
  exact extend_mul hx hy _ h

/-- The pointwise stabilizer test on Mathlib tensor products. -/
theorem mem_pointGroup_iff_fixed {E : Type*} [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis (Fin r) ℂ E) (g : E ≃ₗ[ℂ] E) (hF : Polarized w a Q F) :
    LinearMap.toMatrix b b g.toLinearMap ∈ pointGroup w a F ↔
      ∀ x : Mixed r, x.IsHodge w a F →
        let v := (tensorCoordinates b x.p x.q).symm x.matrix
        tensorAction x.p x.q g v = v := by
  have hi : IsUnit (LinearMap.toMatrix b b g.toLinearMap).det :=
    Matrix.isUnit_det_of_right_inverse (B := LinearMap.toMatrix b b g.symm.toLinearMap)
      (by rw [← LinearMap.toMatrix_comp b b b, LinearEquiv.comp_symm, LinearMap.toMatrix_id])
  rw [pointGroup_eq_stabilizer hF]
  exact ⟨fun h x hx => (x.fixedBy_iff_tensor b g).mp (h.2 x hx),
    fun h => ⟨isUnit_iff_ne_zero.mp hi,fun x hx => (x.fixedBy_iff_tensor b g).mpr (h x hx)⟩⟩

end
end ZilberPink.Coordinates.HodgeClasses
