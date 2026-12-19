import ZilberPink.ACJSeparated
import ZilberPink.ACFMarkers

/-!
# Marker test from a comparison of readings

The hypotheses state how a test on readings behaves
under bounded ambiguity and how an exact reading on
the annihilator implies a hot quotient. The number
of real copies may vary with the sample.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Filter

variable {q : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)]
    (I : Ultrafilter ℕ) (u : ℕ → ℕ) (A : ∀ i, Action (Γ i) (Space q))
    (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))

open Readings

variable (s h b : ℕ → ℕ) (t : ℕ) (Δ : Subgroups q)

abbrev Reading := ∀ i, BandLabels (J i) (h i) (b i) → BandLabels (J i) (h i) (b i)

def Similar (x y : Reading J h b) : Prop :=
  ∀ᶠ i in (I : Filter ℕ), Ambiguity (x i) (y i) (5^(b i*q)) ∧ Ambiguity (y i) (x i) (5^(b i*q))

def Split (x : Reading J h b) : Prop :=
  ∀ᶠ i in (I : Filter ℕ), IsSplit (QuotientAddGroup.mk' (annihilator (F i) (J i) (Δ i) (h i) (b i))) (x i)

structure Unread where
  choices : ∀ i, Index (J i) (b i) → ℕ
  bound : ∀ᶠ i in (I : Filter ℕ), ∀ j, 0 < choices i j ∧ choices i j ∣ 2^(h i) ∧
    choices i j ≤ (parameter q (s i))^t

variable {I J s h b t}

def Unread.read (L : Unread I J s h b t) : Reading J h b :=
  fun i => literal (modulus (J i) (h i) (b i)) (L.choices i)

theorem Unread.exists_split (L : Unread I J s h b t)
    (hc : ∀ᶠ i in (I : Filter ℕ), ∀ f, (F i).Character f (J i) (Δ i) (h i) →
      (parameter q (s i))^t < maxHeight f) :
    ∃ x : Reading J h b, Split I F J h b Δ x ∧ Similar I J h b L.read x := by
  classical
  let P (i : ℕ) (x : BandLabels (J i) (h i) (b i) → BandLabels (J i) (h i) (b i)) :=
    IsSplit (QuotientAddGroup.mk' (annihilator (F i) (J i) (Δ i) (h i) (b i))) x ∧
      Ambiguity (L.read i) x (5^(b i*q)) ∧ Ambiguity x (L.read i) (5^(b i*q))
  have he : ∀ᶠ i in (I : Filter ℕ), ∃ x, P i x := by
    filter_upwards [hc,L.bound] with i hi hl
    exact splitBand_of_characters _ _ _ _ _ _ hi (fun j => (hl j).1)
      (fun j => (hl j).2.1) (fun j => (hl j).2.2)
  let x : Reading J h b := fun i => if hz : ∃ x, P i x then hz.choose else id
  have hx : ∀ᶠ i in (I : Filter ℕ), P i (x i) := by
    filter_upwards [he] with i hi
    simpa only [x,dif_pos hi] using hi.choose_spec
  exact ⟨x,hx.mono fun _ hi => hi.1,hx.mono fun _ hi => hi.2⟩

variable (I J s h t)

structure ReadingTest (left : Subgroups q → Prop) where
  copies : ℕ → ℕ
  unread : Unread I J s h copies t
  accepts : Reading J h copies → Prop
  split : ∀ x, Split I F J h copies Δ x → accepts x
  compare : ∀ x, Similar I J h copies unread.read x → accepts x → accepts unread.read
  grade : accepts unread.read → left (fun i => thick ((F i).space (J i)) (h i))

variable {I F J s h t Δ}

theorem ReadingTest.hot {left : Subgroups q → Prop} (H : ReadingTest I F J s h t Δ left)
    (hc : ∀ᶠ i in (I : Filter ℕ), ∀ f, (F i).Character f (J i) (Δ i) (h i) →
      (parameter q (s i))^t < maxHeight f) :
    left (fun i => thick ((F i).space (J i)) (h i)) := by
  obtain ⟨x,hx,hm⟩ := H.unread.exists_split F Δ hc
  exact H.grade (H.compare x hm (H.split x hx))

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
