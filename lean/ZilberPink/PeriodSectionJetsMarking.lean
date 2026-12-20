import ZilberPink.PeriodSectionJetsFrame

/-!
# Coordinates on the filtered Lie fibers at the nodes
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {a : Fin r → ℤ} {U V C : Data r} {M N X Y : Mat r} {z : ℂ}

def AlgebraicBracket (S : Finset ℂ) (C : Data r) : Prop :=
  ∀ z ∈ S, ∀ i j k, IsAlgebraic ℚ (C (some i) z j k)

private theorem respects_map (σ : ArithmeticAut) (h : Respects a U V z M) :
    Respects a (act U σ) (act V σ) (σ z) (σ.toRingHom.mapMatrix M) := by
  constructor
  · intro i j hij
    change σ (M i j) = 0
    rw [h.1 i j hij,map_zero]
  intro u v
  have he (w : Vec r) : (σ.toRingHom.mapMatrix M).mulVec (σ ∘ w) = σ ∘ M.mulVec w :=
    funext fun i => (σ.toRingHom.map_mulVec M w i).symm
  have hs : Function.Surjective (fun w : Vec r => σ ∘ w) := fun w =>
    ⟨σ.symm ∘ w,funext fun i => σ.apply_symm_apply (w i)⟩
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  rw [bracket_acted,he,he,he,bracket_acted,h.2]

theorem agreement_map (σ : ArithmeticAut) (h : Agreement a U V z M N) :
    Agreement a (act U σ) (act V σ) (σ z) (σ.toRingHom.mapMatrix M) (σ.toRingHom.mapMatrix N) :=
  ⟨by rw [← map_mul,h.left,map_one],by rw [← map_mul,h.right,map_one],
    respects_map σ h.forward,respects_map σ h.backward⟩

theorem agreement_compare (h : Agreement a U C z M N) (k : Agreement a V C z X Y)
    {L K : Mat r} (he : X*L = M) (hf : M*K = X) : Agreement a U V z L K := by
  have hl : L = Y*M := by rw [← he,← mul_assoc,k.left,one_mul]
  have hk : K = N*X := by rw [← hf,← mul_assoc,h.left,one_mul]
  refine ⟨by rw [hk,mul_assoc,he,h.left],by rw [hl,mul_assoc,hf,k.left],?_,?_⟩
  · rw [hl]
    exact k.backward.comp h.forward
  rw [hk]
  exact h.backward.comp k.forward

variable {T W : ℂ → Mat r}

def Marking (S : Finset ℂ) (a : Fin r → ℤ) (U C : Data r) (T W : ℂ → Mat r) : Prop :=
  ∀ z ∈ S, Agreement a U C z (T z) (W z)

theorem Marking.acted (h : Marking S a U C T W) (hs : ∀ z ∈ S, IsAlgebraic ℚ z)
    (hc : AlgebraicBracket S C) (σ : ArithmeticAut) :
    Marking S a (act U σ) C (conjugate σ T) (conjugate σ W) := by
  intro z hz
  have ha := σ.fix (hs z hz)
  have hh := agreement_map σ (h z hz)
  rw [← conjugate_apply σ T z,← conjugate_apply σ W z,ha] at hh
  have he (i : Fin r) : act C σ (some i) z = C (some i) z := by
    unfold act conjugate
    rw [ArithmeticAut.fix σ.symm (hs z hz)]
    exact Matrix.ext fun j k => σ.fix (hc z hz i j k)
  have hb (u v : Vec r) : bracket (act C σ) z u v = bracket C z u v := by
    simp only [bracket,he]
  refine ⟨hh.left,hh.right,⟨hh.forward.1,?_⟩,hh.backward.1,?_⟩
  · simpa only [hb] using hh.forward.2
  simpa only [hb] using hh.backward.2

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
