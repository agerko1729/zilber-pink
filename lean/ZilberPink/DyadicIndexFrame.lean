import ZilberPink.ABWMatrix

/-!
# Integral frame invariance over coefficient rings

Preservation is expressed by one block of conjugated matrix
entries. A small integral endomorphism preserving a subgroup
with only long characters must preserve its adapted space.
-/

namespace ZilberPink.DyadicOrbit.ShortRows.Frame

open Set
noncomputable section
local notation "R" => ℤ_[2]

variable {q : ℕ} (F : Frame q) (J : Finset (Fin q)) {K : Type} [CommRing K]

abbrev MatQ (K : Type) (q : ℕ) := Matrix (Fin q) (Fin q) K

def forward (K : Type) [CommRing K] : MatQ K q := fun i j => F.vec j i
def backward (K : Type) [CommRing K] : MatQ K q := fun i => fun j => F.cov i j

theorem left_inverse : F.backward K * F.forward K = 1 := by
  ext i j
  change ∑ k, (F.cov i k:K) * (F.vec j k:K) = _
  simp only [← Int.cast_mul,← Int.cast_sum]
  change ((dotProduct (F.cov i) (F.vec j) : ℤ) : K) = _
  rw [F.pairing,Matrix.one_apply]
  split_ifs <;> simp

def spanAt (K : Type) [CommRing K] : Submodule K (Fin q → K) :=
  Submodule.span K ((fun j i => (F.vec j i : K)) '' (J : Set (Fin q)))

theorem mem_spanAt (v : Fin q → K) :
    v ∈ F.spanAt J K ↔ ∀ i ∉ J, (F.backward K).mulVec v i = 0 := by
  constructor
  · intro hv i hi
    let P := (LinearMap.proj i).comp (F.backward K).mulVecLin
    suffices h : F.spanAt J K ≤ P.ker from h hv
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change (F.backward K * F.forward K) i j = 0
    rw [left_inverse,Matrix.one_apply,if_neg (show i ≠ j from fun e => hi (e.symm ▸ hj))]
  intro h
  let a := (F.backward K).mulVec v
  have he : ∑ j, a j • (fun i => (F.vec j i : K)) = v := by
    have ht : (F.forward K).mulVec a = v := by
      rw [show a = _ from rfl,Matrix.mulVec_mulVec,mul_eq_one_comm.mp (F.left_inverse (K := K)),Matrix.one_mulVec]
    funext i
    rw [Finset.sum_apply,← congrFun ht i]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← he]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ J
  · exact (F.spanAt J K).smul_mem _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  rw [show a j = 0 from h j hj,zero_smul]
  exact Submodule.zero_mem _

def Preserves (B : MatQ K q) : Prop := ∀ i ∉ J, ∀ j ∈ J, (F.backward K * (B * F.forward K)) i j = 0

theorem preserves_iff (B : MatQ K q) : F.Preserves J B ↔ MapsTo B.mulVec (F.spanAt J K) (F.spanAt J K) := by
  constructor
  · intro h
    change F.spanAt J K ≤ (F.spanAt J K).comap B.mulVecLin
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (F.mem_spanAt J _).mpr fun i hi => h i hi j hj
  intro h i hi j hj
  exact (F.mem_spanAt J _).mp (h (Submodule.subset_span ⟨j,hj,rfl⟩)) i hi

theorem preserves_map {L : Type} [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (B : MatQ K q) : F.Preserves J (B.map f) ↔ F.Preserves J B := by
  have hb : F.backward L = (F.backward K).map f := Matrix.ext fun _ _ => (map_intCast f _).symm
  have ha : F.forward L = (F.forward K).map f := Matrix.ext fun _ _ => (map_intCast f _).symm
  simp only [Preserves,hb,ha,← Matrix.map_mul,Matrix.map_apply,map_eq_zero_iff f hf]

theorem preserves_of_short (B : MatQ ℤ q) {D : Submodule R (Space q)} {m c : ℕ} (hc : c ≠ 0)
    (hm : D ≤ F.space J ⊔ multiples (Space q) m)
    (hs : ∀ x ∈ D, (c:R) • (B.map (Int.castRingHom R)).mulVec x ∈ D)
    (hl : ∀ f, F.Character f J D m → c * size (fun j i => B i j) * F.weight * F.weight < maxHeight f) :
    F.Preserves J B := by
  intro i hi j hj
  let v : ZVec q := fun k => dotProduct (F.cov i) (fun a => B a k)
  let u := (c:ℤ) • v
  have hv : height v ≤ size (fun j i => B i j) * F.weight := by
    calc
      height v ≤ ∑ j, height (F.cov i) * height (fun a => B a j) :=
        Finset.sum_le_sum fun _ _ => dot_le _ _
      _ = size (fun j i => B i j) * height (F.cov i) := by rw [← Finset.mul_sum,mul_comm]; rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (F.cov_bound i)
  have hu : height u ≤ c * size (fun j i => B i j) * F.weight := by
    rw [show u = _ from rfl,height_smul,Int.natAbs_natCast,mul_assoc]
    exact Nat.mul_le_mul_left _ hv
  have he (x : Space q) : test u x = F.eval i ((c:R) • (B.map (Int.castRingHom R)).mulVec x) := by
    rw [map_smul]
    change ∑ k, (u k:R) * x k = (c:R) * ((F.backward R).mulVec ((B.map (Int.castRingHom R)).mulVec x)) i
    rw [Matrix.mulVec_mulVec]
    change ∑ k, (u k:R) * x k = (c:R) * ∑ k, (∑ a, (F.cov i a:R) * (B a k:R)) * x k
    simp only [u,v,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,dotProduct,Int.cast_sum,
      ← mul_assoc,Finset.mul_sum]
  have hz : F.intrinsic u j = 0 := by
    by_contra hn
    have hh : F.Character (F.intrinsic u) J D m := by
      refine ⟨⟨j,hj,hn⟩,fun x hx => ?_⟩
      rw [test_intrinsic,he]
      obtain ⟨a,ha,b,hb,he'⟩ := Submodule.mem_sup.mp (hm (hs x hx))
      rw [← he',map_add,F.mem_space.mp ha i hi,zero_add]
      exact map_multiples _ hb
    exact (hl _ hh).not_ge ((F.intrinsic_bound u).trans (Nat.mul_le_mul_right _ hu))
  rw [← mul_assoc]
  change dotProduct ((c:ℤ) • v) (F.vec j) = 0 at hz
  rw [smul_dotProduct,smul_eq_mul] at hz
  have hv' := (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hc)
  simpa only [Matrix.mul_apply,backward,forward,Int.cast_id,v,dotProduct] using hv'

end
end ZilberPink.DyadicOrbit.ShortRows.Frame
