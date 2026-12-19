import ZilberPink.DiskLiftEmbeddings

/-!
# Enumerations of the extensions of a complex embedding
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

abbrev Table (k L : Type) [Field k] [Field L] [Algebra k L] := Fin (Module.finrank k L) → L → ℂ

def Lists (φ : k → ℂ) (f : Table k L) : Prop :=
  (∀ i, f i 0 = 0 ∧ f i 1 = 1 ∧ (∀ x y, f i (x+y) = f i x + f i y) ∧
    (∀ x y, f i (x*y) = f i x * f i y) ∧ ∀ x, f i (algebraMap k L x) = φ x) ∧
  Function.Injective f

def Lists.toMap {φ : k → ℂ} {f : Table k L} (hf : Lists φ f) (i : Fin (Module.finrank k L)) : L →+* ℂ where
  toFun := f i
  map_zero' := (hf.1 i).1
  map_one' := (hf.1 i).2.1
  map_add' := (hf.1 i).2.2.1
  map_mul' := (hf.1 i).2.2.2.1

theorem Above.lists {φ : k →+* ℂ} (A : Above L φ) : Lists φ (fun i x => A.map i x) :=
  ⟨fun i => ⟨map_zero _,map_one _,map_add _,map_mul _,A.extends_map i⟩,
    fun _ _ h => A.injective (RingHom.ext (congrFun h))⟩

theorem Above.permutation {φ : k →+* ℂ} (A : Above L φ) {f : Table k L} (hf : Lists φ f) :
    ∃ e : Equiv.Perm (Fin (Module.finrank k L)), ∀ i, A.map (e i) = hf.toMap i := by
  choose u hu using fun i => A.covers (hf.toMap i) (hf.1 i).2.2.2.2
  have hi : Function.Injective u := by
    intro i j he
    have hh : hf.toMap i = hf.toMap j := by rw [← hu,← hu,he]
    exact hf.2 (congrArg (fun p : L →+* ℂ => (p : L → ℂ)) hh)
  exact ⟨Equiv.ofBijective u ⟨hi,Finite.surjective_of_injective hi⟩,hu⟩

def Above.permute {φ : k →+* ℂ} (A : Above L φ) (e : Equiv.Perm (Fin (Module.finrank k L))) : Above L φ where
  map := A.map ∘ e
  extends_map i := A.extends_map (e i)
  injective := A.injective.comp e.injective
  covers σ h := by
    obtain ⟨i,hi⟩ := A.covers σ h
    exact ⟨e.symm i,by simpa using hi⟩
  norm y := (Equiv.prod_comp e (fun i => A.map i y)).trans (A.norm y)

variable [FiniteDimensional k L] [Algebra.IsSeparable k L]

theorem Lists.exists_above {φ : k → ℂ} {f : Table k L} (hf : Lists φ f) :
    ∃ (ψ : k →+* ℂ) (A : Above L ψ), (∀ x, ψ x = φ x) ∧ ∀ i y, A.map i y = f i y := by
  let i : Fin (Module.finrank k L) := ⟨0,Module.finrank_pos⟩
  let ψ := (hf.toMap i).comp (algebraMap k L)
  have he : (ψ : k → ℂ) = φ := funext (hf.1 i).2.2.2.2
  obtain ⟨A⟩ := FieldCover.exists_above (L:=L) ψ
  have h : Lists ψ f := he.symm ▸ hf
  obtain ⟨e,he'⟩ := A.permutation h
  exact ⟨ψ,A.permute e,congrFun he,fun j y => DFunLike.congr_fun (he' j) y⟩

theorem Lists.unique {φ : k → ℂ} {f g : Table k L} (hf : Lists φ f) (hg : Lists φ g) :
    ∃ e : Equiv.Perm (Fin (Module.finrank k L)), f ∘ e = g := by
  obtain ⟨ψ,A,hψ,hA⟩ := hf.exists_above
  have he : (ψ : k → ℂ) = φ := funext hψ
  have h : Lists ψ g := he.symm ▸ hg
  obtain ⟨e,he'⟩ := A.permutation h
  exact ⟨e,funext fun i => funext fun y => (hA (e i) y).symm.trans (DFunLike.congr_fun (he' i) y)⟩

end FieldCover
end
end ZilberPink.Precision.DiskMoments
