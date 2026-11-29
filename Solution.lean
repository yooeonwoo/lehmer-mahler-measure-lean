/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LehmerMahler

@[expose] public section

open Polynomial

namespace LehmerMahlerMeasureProblem

open LehmerMahlerMeasureProblem

theorem lehmer_mahler_measure_problem.variants.not_reciprocal (f : ℤ[X]) (hi : Irreducible f)
    (hf : mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f) :
    mahlerMeasureZ f ≥ mahlerMeasureZ (X^3 - X - 1) :=
  SmythProof.not_reciprocal f hi hf hf'

theorem lehmer_mahler_measure_problem.variants.odd (f : ℤ[X])
    (hf : mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f) (hf'' : f.reverse ≠ -f)
    (hodd : f.HasOddCoeffs) :
    mahlerMeasureZ f ≥ mahlerMeasureZ (X^2 - X - 1) :=
  OddMahlerProof.odd_coeffs f hf hf' hf'' hodd

end LehmerMahlerMeasureProblem
