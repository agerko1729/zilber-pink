import ZilberPink.RiemannModelPrime
import ZilberPink.ArithmeticAutomorphism

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

structure Model (P : Finset ℂ) (n : ℕ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [t2 : T2Space Ω]
  π : Ω → punctured P
  S : Sheets π
  F : S.CoordinatesOn n

attribute [instance] Model.top Model.t2

namespace Model

def of {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {π : Ω → punctured P}
    {S : Sheets π} (F : S.CoordinatesOn n) : Model P n := ⟨Ω,π,S,F⟩

def Conjugate (M : Model P n) (σ : ℂ ≃+* ℂ) (N : Model Q n) : Prop :=
  (fun v => σ ∘ v) '' range M.F.pos = range N.F.pos

def HasConjugates (M : Model P n) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ), (∀ z, z ∈ P ↔ σ z ∈ P) → ∃ N : Model P n, M.Conjugate σ N

def IsArithmetic (M : Model P n) : Prop :=
  ∀ σ : ArithmeticAut, ∀ x, ∃ y, M.F.pos y = σ ∘ M.F.pos x

theorem IsArithmetic.conjugate {M : Model P n} (h : M.IsArithmetic) (σ : ArithmeticAut) :
    M.Conjugate σ.toRingEquiv M := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact h σ x
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h σ.symm x
  exact ⟨_,mem_range_self y,by rw [hy]; exact funext fun i => σ.apply_symm_apply _⟩

namespace Conjugate

variable {M : Model P n} {N : Model Q n} {K : Model R n} {σ τ : ℂ ≃+* ℂ}

theorem ident (M : Model P n) : M.Conjugate 1 M := image_id _

theorem trans (h : M.Conjugate σ N) (k : N.Conjugate τ K) : M.Conjugate (σ.trans τ) K := by
  unfold Conjugate at *
  rw [← k,← h,image_image]
  rfl

theorem symm (h : M.Conjugate σ N) : N.Conjugate σ.symm M := by
  unfold Conjugate at *
  rw [← h,image_image]
  have he : (fun v : Fin (n+1) → ℂ => σ.symm ∘ (σ ∘ v)) = id :=
    funext fun _ => funext fun _ => σ.symm_apply_apply _
  rw [he,image_id]

theorem exists_map (h : M.Conjugate σ N) (x : M.Ω) : ∃ y, N.F.pos y = σ ∘ M.F.pos x :=
  show σ ∘ M.F.pos x ∈ range N.F.pos by rw [← h]; exact mem_image_of_mem _ (mem_range_self x)

def map (h : M.Conjugate σ N) (x : M.Ω) := (h.exists_map x).choose

theorem pos (h : M.Conjugate σ N) (x : M.Ω) : N.F.pos (h.map x) = σ ∘ M.F.pos x :=
  (h.exists_map x).choose_spec

theorem proj (h : M.Conjugate σ N) (x : M.Ω) : (N.π (h.map x)).val = σ (M.π x).val :=
  congrFun (h.pos x) 0

@[simp] theorem map_ident (M : Model P n) (x : M.Ω) : (ident M).map x = x :=
  M.F.pos_inj ((ident M).pos x)

theorem map_trans (h : M.Conjugate σ N) (k : N.Conjugate τ K) (x : M.Ω) :
    (h.trans k).map x = k.map (h.map x) := by
  apply K.F.pos_inj
  rw [pos,pos,pos]
  rfl

@[simp] theorem symm_map (h : M.Conjugate σ N) (x : M.Ω) : h.symm.map (h.map x) = x := by
  apply M.F.pos_inj
  rw [pos,pos]
  exact funext fun _ => σ.symm_apply_apply _

@[simp] theorem map_symm (h : M.Conjugate σ N) (y : N.Ω) : h.map (h.symm.map y) = y := h.symm.symm_map y

def equiv (h : M.Conjugate σ N) : M.Ω ≃ N.Ω := ⟨h.map,h.symm.map,h.symm_map,h.map_symm⟩

end Conjugate
end Model

end
end ZilberPink.RiemannCover
