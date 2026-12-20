import ZilberPink.GaugeLineSteps
import ZilberPink.DiskFlowConst

/-!
# Horizontal filtered Lie isomorphisms as germs
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow

def Respects (a : Fin r → ℤ) (A B : Data r) (z : ℂ) (M : Mat r) :=
  upper a M ∧ ∀ u v, M.mulVec (bracket A z u v) = bracket B z (M.mulVec u) (M.mulVec v)

structure Agreement (a : Fin r → ℤ) (A B : Data r) (z : ℂ) (M N : Mat r) : Prop where
  left : N*M = 1
  right : M*N = 1
  forward : Respects a A B z M
  backward : Respects a B A z N

def Along (a : Fin r → ℤ) (A B : Data r) (F G : ℂ → Mat r) (z : ℂ) :=
  Between (A none) (B none) F z ∧ Between (B none) (A none) G z ∧ Agreement a A B z (F z) (G z)

def Germ (a : Fin r → ℤ) (A B : Data r) (z : ℂ) (M : Mat r) :=
  ∃ F G, F z = M ∧ ∀ᶠ w in 𝓝 z, Along a A B F G w

def RigidAt (a : Fin r → ℤ) (A : Data r) (z : ℂ) := ∀ M, Germ a A A z M → M = 1

variable {z : ℂ} {M N : Mat r}

theorem Respects.comp (h : Respects a B C z N) (k : Respects a A B z M) : Respects a A C z (N*M) := by
  refine ⟨upper_mul h.1 k.1,fun u v => ?_⟩
  simp only [← Matrix.mulVec_mulVec,k.2,h.2]

theorem Along.symm (h : Along a A B F G z) : Along a B A G F z :=
  ⟨h.2.1,h.1,h.2.2.right,h.2.2.left,h.2.2.backward,h.2.2.forward⟩

theorem between_mul {X Y Z : ℂ → Mat r} (h : Between Y Z G z) (k : Between X Y F z) :
    Between X Z (fun w => G w * F w) z := by
  apply (h.fun_mul k).congr_deriv
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

theorem Along.comp {U W : ℂ → Mat r} (h : Along a B C U W z) (k : Along a A B F G z) :
    Along a A C (fun t => U t * F t) (fun t => G t * W t) z := by
  refine ⟨between_mul h.1 k.1,between_mul k.2.1 h.2.1,?_,?_,
    h.2.2.forward.comp k.2.2.forward,k.2.2.backward.comp h.2.2.backward⟩
  · rw [mul_assoc,← mul_assoc (W z),h.2.2.left,one_mul,k.2.2.left]
  rw [mul_assoc,← mul_assoc (F z),k.2.2.right,one_mul,h.2.2.right]

theorem RigidAt.unique (h : RigidAt a A z) (f : Germ a A B z M) (g : Germ a A B z N) : M = N := by
  obtain ⟨F,G,rfl,hf⟩ := f
  obtain ⟨U,W,rfl,hu⟩ := g
  have he : W z * F z = 1 := h _ ⟨_,_,rfl,(hu.and hf).mono fun t ht => ht.1.symm.comp ht.2⟩
  calc
    _ = (U z * W z) * F z := by rw [hu.self_of_nhds.2.2.right,one_mul]
    _ = U z := by rw [mul_assoc,he,mul_one]

end FilteredLine
end
end ZilberPink.Fuchsian
