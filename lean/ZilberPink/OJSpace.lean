import ZilberPink.OJColumn

/-!
# Inverse image of a direct sum of sampled subspaces

The first Vandermonde matrix evaluates the scalar coefficients of
the frame columns. The inverse of the second acts on the copies
of the ambient vector space.
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix

noncomputable section

abbrev Space (l r : ℕ) := Index l r → ℂ

variable {l r h : ℕ} {a : Fin l → ℂ}

noncomputable def mix (A : Matrix (Fin l) (Fin l) ℂ) : Space l r →ₗ[ℂ] Space l r where
  toFun v p := A.mulVec (fun i => v (i,p.2)) p.1
  map_add' v w := funext fun p => congrFun (A.mulVec_add (fun i => v (i,p.2)) (fun i => w (i,p.2))) p.1
  map_smul' c v := funext fun p => congrFun (A.mulVec_smul c (fun i => v (i,p.2))) p.1

theorem mix_mul (A B : Matrix (Fin l) (Fin l) ℂ) (v : Space l r) :
    mix A (mix B v) = mix (A * B) v := by
  ext p
  exact congrFun (mulVec_mulVec (fun i => v (i,p.2)) A B) p.1

@[simp] theorem mix_one (v : Space l r) : mix 1 v = v := by
  ext p
  exact congrFun (one_mulVec (fun i => v (i,p.2))) p.1

theorem mix_surjective {A : Matrix (Fin l) (Fin l) ℂ} (hA : IsUnit A.det) :
    Function.Surjective (mix (r := r) A) := by
  intro v
  exact ⟨mix A⁻¹ v, by rw [mix_mul, mul_nonsing_inv _ hA, mix_one]⟩

noncomputable def evaluateFrame (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) : Space l h →ₗ[ℂ] Space l r where
  toFun v p := (B (a p.1 * s)).mulVec (fun j => v (p.1,j)) p.2
  map_add' v w := funext fun p => congrFun
    ((B (a p.1 * s)).mulVec_add (fun j => v (p.1,j)) (fun j => w (p.1,j))) p.2
  map_smul' c v := funext fun p => congrFun
    ((B (a p.1 * s)).mulVec_smul c (fun j => v (p.1,j))) p.2

theorem mem_evaluateFrame (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) (v : Space l r) :
    v ∈ (evaluateFrame a s B).range ↔ ∀ i, (fun j => v (i,j)) ∈ (B (a i * s)).mulVecLin.range := by
  constructor
  · rintro ⟨w,rfl⟩ i
    exact ⟨fun j => w (i,j),rfl⟩
  intro hv
  choose w hw using hv
  exact ⟨fun p => w p.1 p.2,funext fun p => congrFun (hw p.1) p.2⟩

def sampledSpace (a : Fin l → ℂ) (u s : ℂ) (B : Frame r h) : Submodule ℂ (Space l r) :=
  (evaluateFrame a s B).range.map (mix (nodes a u)⁻¹)

theorem mem_sampledSpace (ha : Function.Injective a) {u : ℂ} (hu : u ≠ 0)
    (s : ℂ) (B : Frame r h) (v : Space l r) :
    v ∈ sampledSpace a u s B ↔
      ∀ i, (fun j => mix (nodes a u) v (i,j)) ∈ (B (a i * s)).mulVecLin.range := by
  rw [← mem_evaluateFrame]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rwa [mix_mul, mul_nonsing_inv _ (det_nodes ha hu), mix_one]
  exact fun hw => ⟨_,hw,by rw [mix_mul, nonsing_inv_mul _ (det_nodes ha hu), mix_one]⟩

theorem mix_single (A : Matrix (Fin l) (Fin l) ℂ) (k : Index l h) (i : Fin l) :
    (fun j => mix A (Pi.single k 1) (i,j)) = A i k.1 • Pi.single k.2 1 := by
  ext j
  change A.mulVec (fun t => (Pi.single k 1 : Space l h) (t,j)) i =
    A i k.1 * (Pi.single k.2 1 : Fin h → ℂ) j
  by_cases hj : j = k.2
  · have he : (fun t => (Pi.single k 1 : Space l h) (t,j)) = Pi.single k.1 1 := by
      ext t
      simp [Pi.single_apply, Prod.ext_iff, hj]
    rw [he, mulVec_single_one, hj, Pi.single_eq_same, mul_one]
    rfl
  · have he : (fun t => (Pi.single k 1 : Space l h) (t,j)) = 0 := by
      ext t
      exact Pi.single_eq_of_ne (fun e => hj (congrArg Prod.snd e)) _
    rw [he, mulVec_zero, Pi.single_eq_of_ne hj, mul_zero]
    rfl

def sampledMap (a : Fin l → ℂ) (u s : ℂ) (B : Frame r h) : Space l h →ₗ[ℂ] Space l r :=
  (mix (nodes a u)⁻¹).comp ((evaluateFrame a s B).comp (mix (nodes a s)))

theorem sampledMap_single (a : Fin l → ℂ) (u s : ℂ) (B : Frame r h) (k : Index l h) :
    sampledMap a u s B (Pi.single k 1) = sampledColumn a u s B k := by
  have he : evaluateFrame a s B (mix (nodes a s) (Pi.single k 1)) =
      fun p => shifted B k (a p.1 * s) p.2 := by
    ext p
    change (B (a p.1 * s)).mulVec (fun j => mix (nodes a s) (Pi.single k 1) (p.1,j)) p.2 = _
    rw [mix_single, mulVec_smul, mulVec_single_one]
    rfl
  change mix (nodes a u)⁻¹ (evaluateFrame a s B (mix (nodes a s) (Pi.single k 1))) = _
  rw [he]
  rfl

theorem span_sampledColumn (ha : Function.Injective a) (u : ℂ) {s : ℂ} (hs : s ≠ 0)
    (B : Frame r h) :
    Submodule.span ℂ (Set.range (sampledColumn a u s B)) = sampledSpace a u s B := by
  let b := Pi.basisFun ℂ (Index l h)
  have he : sampledColumn a u s B = sampledMap a u s B ∘ b := by
    funext k
    rw [Function.comp_apply, Pi.basisFun_apply, sampledMap_single]
  have hm : (mix (r := h) (nodes a s)).range = ⊤ :=
    LinearMap.range_eq_top.mpr (mix_surjective (det_nodes ha hs))
  rw [he, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, sampledMap,
    LinearMap.range_comp, LinearMap.range_comp, hm, Submodule.map_top]
  rfl

end
end ZilberPink.OrbitDescent.Jet
