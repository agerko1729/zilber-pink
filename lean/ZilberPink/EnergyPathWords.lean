import ZilberPink.EnergyPathLine
import ZilberPink.YXConclusion

/-!
# Short walks for words and inverse letters

The deck maps denote a right action. The tail of a
word is traversed before a translated walk for its
first letter.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
  {P : Finset ℂ} {R ε C t : ℝ} {p q : Ω} {S : Set F}

omit [Group F] in
theorem ShortWalk.deck (h : ShortWalk X.z P R ε p q C) (a : F) :
    ShortWalk X.z P R ε (X.deck a p) (X.deck a q) C :=
  h.map (X.continuous a) (fun x => congrArg Subtype.val (X.preserves a x))

theorem Generators.shortLetter (h : Generators X P p R ε S) (hn : P.Nonempty) (he : 0 < ε)
    (hr : RightDeck X) {a : F} (ha : a ∈ alphabet S) :
    ShortWalk X.z P R ε p (X.deck a p) (segmentCount P.card R ε / 50) := by
  have hc : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  rcases ha with ha | ⟨b,hb,rfl⟩
  · obtain ⟨w,h₁,h₂⟩ := h.access a ha
    exact ((h₁.shortWalk hn he).trans (h₂.symm.shortWalk hn he) hc hn he).mono (by linarith)
  obtain ⟨w,h₁,h₂⟩ := h.access b hb
  have hu := ((h₂.shortWalk hn he).trans (h₁.symm.shortWalk hn he) hc hn he).deck b⁻¹
  rw [← hr.mul,mul_inv_cancel,hr.one] at hu
  exact hu.mono (by linarith)

theorem Generators.shortWord (h : Generators X P p R ε S) {A : Axis} (hA : Bounds P (X.z p) R ε A)
    (hr : RightDeck X) (v : List F) (hv : ∀ a ∈ v, a ∈ alphabet S) :
    ShortWalk X.z P R ε p (X.deck v.prod p) (v.length * (segmentCount P.card R ε / 50)) := by
  have hc : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  induction v with
  | nil =>
      rw [List.length_nil,Nat.cast_zero,zero_mul,List.prod_nil,hr.one]
      exact ShortWalk.refl ⟨by linarith [hA.base,hA.radius_pos],fun x hx => (hA.apart x hx).trans (A.dx _ _)⟩
  | cons a v ih =>
      have h₁ := ih (fun q hq => hv q (List.mem_cons_of_mem a hq))
      have h₂ := (h.shortLetter hA.nonempty hA.pos hr (hv a (by simp))).deck v.prod
      rw [List.prod_cons,hr.mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact h₁.trans h₂ hc hA.nonempty hA.pos

theorem PuncturedLine.shortWalk (H : PuncturedLine X P p t)
    (h : Generators X P p (sizeScale P.card t) (gapScale P.card t) S)
    (v : List F) (hv : ∀ a ∈ v, a ∈ alphabet S) :
    ShortWalk X.z P (sizeScale P.card t) (gapScale P.card t) p (X.deck v.prod p)
      (12000 * P.card * v.length * (1+t+Real.log (P.card+1))) := by
  obtain ⟨A,hA⟩ := H.axis
  have hc := count_le P.card (Finset.card_pos.mpr H.nonempty) H.scale
  apply (h.shortWord hA H.deck v hv).mono
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) v.length)]

end ZilberPink.Energy.Cut
