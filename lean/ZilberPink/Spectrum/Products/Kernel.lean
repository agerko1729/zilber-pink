import ZilberPink.Spectrum.Presentations.Families

/-!
# A linear map supplied as a tensor

Pair the output and input labels at each site. The resulting
kernel pays the geometric cost of a map, while the norm cost
uses the full matrix acting on vectors. Both bounds persist
under grouping and with arbitrary spectators. See §§A1, B4 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic
open Tensor NumberField
noncomputable section
namespace Operator
variable {ι : Type} {K L : Type*}

def kernel (X Y : Raw ι L) (M : Y.Index → X.Index → K) : Raw ι K :=
  ⟨fun i => Y.site i × X.site i, fun z => M (fun i => (z i).1) (fun i => (z i).2)⟩

/-- Multiply by the entries selected from a resource, then sum
over the input. Each selection and contraction is local. -/
private theorem contract [Fintype ι] [DecidableEq ι] [Field K] (X Y R : Raw ι K)
    (M : Y.Index → X.Index → K) (w : ∀ i, Y.site i → X.site i → K)
    (s : ∀ i, Y.site i → X.site i → R.site i)
    (hm : ∀ y x, M y x = tensor w y x * R.val (fun i => s i (y i) (x i))) :
    (Y.replace (act M X.val)).Restr (X.times R) := by
  classical
  let e : X.Index × R.Index ≃ (X.times R).Index := (Equiv.arrowProdEquivProdArrow ..).symm
  refine ⟨fun i y p => if p.2 = s i y p.1 then w i y p.1 else 0, fun y => ?_⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change ∑ x, M y x * X.val x = ∑ x : X.Index, ∑ z : R.Index,
    (∏ i, if z i = s i (y i) (x i) then w i (y i) (x i) else 0) * (X.val x * R.val z)
  refine Finset.sum_congr rfl fun x _ => ?_
  let z₀ := fun i => s i (y i) (x i)
  have he (z : R.Index) : (∏ i, if z i = s i (y i) (x i) then w i (y i) (x i) else 0) =
      if z = z₀ then tensor w y x else 0 := by
    rw [Fintype.prod_ite_zero]
    simp only [funext_iff, z₀, tensor]
  simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm]
  ring

variable [Field K] [NumberField K] [Scaling K] {W : Config ℂ → ℝ} {F : ModularFamily K W}

open private split from ZilberPink.Spectrum.Adelic.Operators in
open private log_mul_le from ZilberPink.Spectrum.Transport in
theorem uniform_kernel (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : Places K) (X Y : Raw C.leg K)
    (M : Y.Index → X.Index → K) (hY : Y.val = act M X.val) {b : ℝ} (hb : 0 ≤ b) (hM : Bound v M b) :
    Uniform F C C v X Y (F.prices C (ofRaw (kernel X Y M))) b := by
  classical
  intro D f g hd hf hg A
  have he : g = f := funext fun i => hd (congrFun (hg.symm.trans hf) i)
  subst g
  let U := A.times (Raw.merge f X)
  let V := A.times (Raw.merge f Y)
  let R := Raw.merge f (kernel X Y M)
  let w (i : D.leg) (y : V.site i) (x : U.site i) := if x.1 = y.1 then (1:K) else 0
  let s (i : D.leg) (y : V.site i) (x : U.site i) : R.site i := fun j => (y.2 j,x.2 j)
  let N (y : V.Index) (x : U.Index) := tensor w y x * R.val (fun i => s i (y i) (x i))
  let δ (z t : A.Index) := if t = z then (1:K) else 0
  have hδ : Bound v δ 1 := bound_equiv (Equiv.refl _) (fun u y => by simp [act,δ])
  have hprod (z : A.Index) (y : Y.Index) (t : A.Index) (x : X.Index) :
      N (split f A Y (z,y)) (split f A X (t,x)) = δ z t * M y x := by
    change (∏ i, if t i = z i then (1:K) else 0) * M y x = _
    simp only [Fintype.prod_boole, ← funext_iff, δ]
  have hn : Bound v N b := by
    simpa only [one_mul] using hδ.product hM hb (split f A X) (split f A Y) hprod
  refine ⟨act N, ?_, fun u => ⟨hn.norm hb u, fun _ => ?_⟩⟩
  · funext t
    obtain ⟨⟨z,y⟩,rfl⟩ := (split f A Y).surjective t
    change A.val z * Y.val y = ∑ x, N (split f A Y (z,y)) x * U.val x
    rw [← (split f A X).sum_comp, Fintype.sum_prod_type]
    simp only [hprod,δ,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [hY]
    change A.val z * (∑ x, M y x * X.val x) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  have hr := contract (U.replace u) V R N w s (fun _ _ => rfl)
  have hm : MonotoneMap (· ≤ ·) (F.eval D) := fun _ _ h => F.mono D _ _ (blocked_of_le h)
  have hp := (log_mono (F.eval D) hm (restricts.mpr hr)).trans
    (log_mul_le (F.eval D) hm (ofRaw (U.replace u)) (ofRaw R))
  have hc : F.prices C (ofRaw (kernel X Y M)) = F.prices D (ofRaw R) := F.compatible C D f hf _
  rw [hc]
  exact (mul_le_mul_of_nonneg_left hp (hw D)).trans_eq (mul_add ..)

end Operator

namespace Evaluation
open Operator
variable {K : Type*} [Field K] [NumberField K] [Scaling K] {W : Config ℂ → ℝ}
    {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D)
    (C : Config ℂ)
include ht hw

theorem kernel_bound (v : Places K) (X Y : Raw C.leg K) (M : Y.Index → X.Index → K)
    (hY : Y.val = act M X.val) {b : ℝ} (hb : 0 ≤ b) (hM : Bound v M b) :
    U.val.val C v Y ≤ U.val.val C v X * Real.exp (F.prices C (ofRaw (kernel X Y M))) * b^τ :=
  (uniform_kernel (F:=F) hw C v X Y M hY hb hM).bound ht hb U

/-- Only the kernel needs to be defined over the number field. -/
theorem complex_kernel_bound [IsTotallyComplex K] (v : InfinitePlace K) (X Y : Raw C.leg ℂ)
    (M : Y.Index → X.Index → K) (hY : Y.val = act (fun y x => v.embedding (M y x)) X.val)
    {b : ℝ} (hb : 0 ≤ b) (hM : Bound (.inl v) M b) :
    U.complexPrice ht hw C v Y ≤
      U.complexPrice ht hw C v X * Real.exp (F.prices C (ofRaw (kernel X Y M))) * b^τ := by
  let p := U.complexPrice ht hw C v
  let c := Real.exp (F.prices C (ofRaw (kernel X Y M)))
  let L := act (fun y x => v.embedding (M y x))
  have hc : Continuous (fun u => L u) := by
    apply continuous_pi
    intro y
    change Continuous (fun u : X.Index → ℂ => ∑ x, v.embedding (M y x) * u x)
    fun_prop
  let Q u := p (Y.replace (L u)) ≤ p (X.replace u) * c * b^τ
  have hq : IsClosed {u | Q u} := isClosed_le ((U.complex_continuous ht hw C v Y).comp hc)
    (((U.complex_continuous ht hw C v X).mul continuous_const).mul continuous_const)
  suffices Q X.val by
    change p (Y.replace (L X.val)) ≤ _ at this
    rwa [← hY] at this
  refine (dense_entries v X.Index).induction_on (p:=Q) X.val hq fun u => ?_
  let X' : Raw C.leg K := ⟨X.site,u⟩
  let Y' : Raw C.leg K := ⟨Y.site,act M u⟩
  have he : L (v.embedding ∘ u) = (Y'.mapField v.embedding).val := by
    funext y
    change _ = v.embedding (∑ x, M y x * u x)
    simp only [map_sum, map_mul]
    rfl
  change p (Y.replace (L (v.embedding ∘ u))) ≤ _
  rw [he]
  change U.complexPrice ht hw C v (Y'.mapField v.embedding) ≤
    U.complexPrice ht hw C v (X'.mapField v.embedding) * c * b^τ
  rw [U.complex_map, U.complex_map]
  exact U.kernel_bound ht hw C (.inl v) X' Y' M rfl hb hM

end Evaluation
end
end ZilberPink.Spectrum.Adelic

/-!
## Changing the hub to the opposite side of the cloud

Pull both the geometric family and the local evaluation back along
the same bijection. Reflection across the imaginary axis fixes every
cloud site and reverses the hub. This realizes the opposite hub in
§B4 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
without requiring any symmetry of the evaluation.
-/

namespace ZilberPink.Spectrum
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}

namespace Adelic

private def pullPoint (e : ℂ ≃ ℂ) (U : Point F τ) : Point (F.pull e) τ :=
  ⟨fun C v T => U.val (C.move e) v T,fun C v T => U.property (C.move e) v T⟩

private theorem pull_continuous (e : ℂ ≃ ℂ) : Continuous (pullPoint (F:=F) (τ:=τ) e) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun C => (continuous_apply (C.move e)).comp continuous_subtype_val

private theorem pull_local (e : ℂ ≃ ℂ) (s : Finset ℂ) :
    Set.MapsTo (pullPoint e) (localPoints F τ (s.image e)) (localPoints (F.pull e) τ s) := by
  rintro U ⟨c,ψ,hc,hψ,hu⟩
  let d : Chart (F.pull e) :=
    { frame := c.frame.move e.symm
      distinct := e.symm.injective.comp c.distinct
      w := c.w, pos := c.pos, eval := c.eval, mono := c.mono
      price := fun T =>
        (congrArg (fun p : c.frame.leg → ℂ => F.prices (Config.of p) T)
          (funext fun i => e.apply_symm_apply (c.frame.point i))).trans (c.price T) }
  refine ⟨d,ψ,?_,hψ,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hc (e x) (Finset.mem_image_of_mem e hx)
    exact ⟨i,e.symm_apply_eq.mpr hi⟩
  intro C p h v T
  apply hu (C.move e) p _ v T
  exact funext fun i => e.eq_symm_apply.mp (congrFun h i)

def Evaluation.pull (U : Evaluation F τ) (e : ℂ ≃ ℂ) : Evaluation (F.pull e) τ :=
  ⟨pullPoint e U.val, Set.mem_iInter.mpr fun s =>
    (pull_local e s).closure (pull_continuous e) (Set.mem_iInter.mp U.property (s.image e))⟩

theorem Evaluation.complex_pull [IsTotallyComplex K] (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (e : ℂ ≃ ℂ) (C : Config ℂ) (v : InfinitePlace K)
    (T : Raw C.leg ℂ) :
    (U.pull e).complexPrice ht (fun D => hw (D.move e)) C v T =
      U.complexPrice ht hw (C.move e) v T := by
  let hw' := fun D : Config ℂ => hw (D.move e)
  refine of_dense v T (P:=fun X => (U.pull e).complexPrice ht hw' C v X =
    U.complexPrice ht hw (C.move e) v X)
    (isClosed_eq ((U.pull e).complex_continuous ht hw' C v T)
      (U.complex_continuous ht hw (C.move e) v T)) ?_
  intro X
  rw [(U.pull e).complex_map,U.complex_map]
  rfl

end Adelic

namespace Placement

def reflection : ℂ ≃ ℂ where
  toFun z := -starRingEnd ℂ z
  invFun z := -starRingEnd ℂ z
  left_inv z := by simp
  right_inv z := by simp

theorem reflection_pair (hd : ∀ x y, W (Config.pair x y) = dist x y) (x y : ℂ) :
    (W ∘ Config.move reflection) (Config.pair x y) = dist x y := by
  rw [Function.comp_apply,Config.move_pair,hd]
  exact (dist_neg_neg _ _).trans (Complex.isometry_conj.dist_eq x y)

theorem reflection_site {κ : Type} (h : κ → ℝ) (a : ℝ) :
    reflection ∘ (plane h).site a = (plane h).site (-a) := by
  funext i
  cases i <;> apply Complex.ext <;> simp [site,plane,reflection]

end Placement

theorem Adelic.Evaluation.complex_reflection [IsTotallyComplex K] (U : Adelic.Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (h : κ → ℝ) (v : InfinitePlace K) (a : ℝ) (T : Raw (Option κ) ℂ) :
    (U.pull Placement.reflection).complexPrice ht (fun D => hw (D.move Placement.reflection))
      ((Placement.plane h).config a) v T = U.complexPrice ht hw ((Placement.plane h).config (-a)) v T := by
  rw [U.complex_pull]
  exact congrArg (fun p => U.complexPrice ht hw (Config.of p) v T) (Placement.reflection_site h a)

namespace Presentation

def Data.opposite (P : Data) : Data :=
  { P with
    width := P.width ∘ Config.move Placement.reflection
    nonneg := fun C => P.nonneg (C.move Placement.reflection)
    pair := Placement.reflection_pair P.pair
    family := P.family.pull Placement.reflection
    eval := P.eval.pull Placement.reflection }

theorem Data.opposite_price (P : Data) (a : ℝ) (T : Raw (Option P.κ) ℂ) :
    P.opposite.eval.complexPrice P.opposite.positive P.opposite.nonneg
      ((Placement.plane P.h).config a) P.place T =
      P.eval.complexPrice P.positive P.nonneg ((Placement.plane P.h).config (-a)) P.place T :=
  P.eval.complex_reflection P.positive P.nonneg P.h P.place a T

def Scales.opposite {α : Type*} {l : Filter α} (M : Scales l) : Scales l :=
  { M with P := fun i => (M.P i).opposite }

end Presentation
end
end ZilberPink.Spectrum
