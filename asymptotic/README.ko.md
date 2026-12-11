[English](README.md) | **한국어**

# ax + ay = z — a → ∞ 점근 정리와 a ≥ 64의 정확한 값

## 결과

M_a(n)은 {1, …, n}의 2-색칠 중에서, ax + ay = z의 단색 순서 해 개수의 최솟값입니다.

    lim_{a→∞} 8a⁶ · liminf_n M_a(n)/n² = lim_{a→∞} 8a⁶ · limsup_n M_a(n)/n² = 1.

**명시적 형태.** 정수 a ≥ 65536과 모든 n에 대해

    (1 − 800/a) · n²/(8a⁶) − 4n  ≤  M_a(n)  ≤  n²/(8a⁶)

입니다. 그래서 1 − 800/a − 32a⁶/n ≤ 8a⁶·M_a(n)/n² ≤ 1입니다. **이 부등식 전체가 Lean 4로 기계 검증됐습니다**(별도 저장소 `mono-axay-z-asymptotic-lean4`, sorry 없음, 표준 공리만).

**뜻.**
- 추측식 n²/(a³D(a)), D = 8a³ + 4a² − 2a + 1은 a → ∞에서 **선두항까지 맞습니다**.
- 기존에 알려진 것은 상한 n²/(2a⁴)(De Loera 외, tight하지 않음)과 상수 없는 Ω(n²)(Costello–Elvin)입니다. 점근 정리는 참값의 차수가 a⁻⁶이고 상수가 1/8임을 보입니다.

**a ≥ 64의 정확한 값 (정리 G4, [`SECOND_ORDER.md`](SECOND_ORDER.md) §8, 논문 12절).** a ≥ 64인 모든 실수 a에서 연속 모델의 최솟값은 정확히

    Ĵ_min(a) = a/D(a),      D(a) = 8a³ + 4a² − 2a + 1

이고, 정수 a ≥ 64와 모든 n에 대해

    n²/(a³D(a)) − 4n  ≤  M_a(n)  ≤  n²/(a³D(a)) + 7n

입니다. 상한은 모든 정수 a ≥ 2에서 성립합니다. 그래서 **정수 a ≥ 64에서 추측 M_a(n) = n²/(a³D(a)) + O(n)이 성립하고, 양쪽 모두 Lean으로 검증했습니다**(`Asym.Mmin_exact_64`). 상한은 이산 g*에서 옵니다. n = a²Dt이면 g*의 문턱이 정확히 블록 끝에 놓여서 계단 밀도가 가산 집합을 빼고 g*와 같고, 이산–연속 비교를 반대 방향으로 쓰면 단색 해가 n²/(a³D) + 4n 이하입니다(`Asym.Mmin_upper_exact`, `SECOND_ORDER.md` §8.6. 처음에는 저장소 본문의 기호 계산으로 얻었습니다). 증명은 정리 G3의 세 곳을 다듬습니다. 균형점 위의 빨강은 비배수라 밀도가 1 − 1/a 이하라는 것, [c, 2c]와 [2c, 1]의 빨강 배수는 빨강 합의 항 W₀가 따로 갚는다는 것, g*의 빨강 꼬리가 만드는 바깥 빨강 쌍을 삼각형 Fubini로 정확히 센다는 것입니다. 그러면 하한 c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a+1)의 최솟값이 정확히 a/D이고, 그 최솟값은 g*의 균형점에서 나옵니다. 나머지 경우는 8a²Ĵ ≥ 1입니다. g*가 a/D를 줍니다. 처음 증명은 a ≥ 32768이 필요했습니다(`Asym.J_exact`, `Asym.Jmin_exact`, `Asym.Mmin_lower_exact`). 32768은 색칠의 문턱 위치를 잡을 때 상수를 넉넉하게 잡아서 나온 것뿐이었습니다. **새로:** 창의 크기가 상수인 보조정리 R(보조정리 R₂), 가정을 약하게 한 보조정리 H(보조정리 H₂), 창을 줄인 먼 빨강 보조정리(보조정리 F₂), 반쪽 빨강 결손이 클 때의 명제 G″의 거친 꼴을 쓰면 같은 증명이 a ≥ 128에서 됩니다(`SECOND_ORDER.md` §8.8). **더 새로:** 명제 G″와 (H)의 핵심 보조정리는 c ≥ 2/5가 아니라 c > 0, c ≥ 1/3만 있으면 됩니다. 보조정리 S의 두 오차를 따로 두는 보조정리 H(보조정리 H₃), 균형점에서 β(c)가 [c, 2c]의 빨강 질량과 같다는 항등식(그래서 β(c) ≤ (c + 2)/a), 흡수 항을 남긴 명제 G″의 거친 꼴을 더하면 같은 증명이 a ≥ 64에서 됩니다(`SECOND_ORDER.md` §8.9). Lean으로 검증했고(`Asym.J_exact_64`, `Asym.Jmin_exact_64`, `Asym.Mmin_lower_exact_64`; a ≥ 128판 `Asym.J_exact_128` 등; 상한 `Asym.J_star_opt`, `Asym.Mmin_upper_exact`), 정확한 계산으로도 대조했습니다(`exact_check.py`, `threshold_check.py`, `discrete_upper_check.py`).

**셋째 항 (정리 G3, [`SECOND_ORDER.md`](SECOND_ORDER.md) §7, 논문 11절).** 정수 a ≥ 64와 모든 n에 대해(처음에는 a ≥ 32768에서 증명했고, a ≥ 64는 정리 G4에서 따라 나옵니다)

    M_a(n)  ≥  (1 − 1/(2a) + 1/(2a²) − 2/a³) · n²/(8a⁶) − 4n

이고, 연속 모델에서는 1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a²Ĵ_min ≤ 4a²/(4a² + 2a − 1)이므로 a²(8a²Ĵ_min − 1 + 1/(2a)) → 1/2입니다. 그래서 추측식 8a³/D = 1 − 1/(2a) + 1/(2a²) − …는 셋째 항까지 맞습니다. 새로 쓴 것은 다음 사실입니다. 균형점 c에서는 c 위의 빨강 질량이 c 아래의 파랑 질량과 같습니다. 그래서 둘째 항에 필요한 c 아래의 파랑 배수가 같은 양의 빨강을 c 위로 밀어내고, 그 일차 비용이 셋째 항입니다. 상한은 간단한 색칠(배수는 [0, A), 배수가 아닌 수는 [0, B)에서 빨강, A = 2a²/(4a² + 2a − 1), B = (2a² + a)/(4a² + 2a − 1))에서 옵니다. Lean으로 검증했고(`Asym.J_third_order`, `Jmin_third_bounds`, `Jmin_third_order`, `Mmin_lower_third`; a ≥ 64판 `J_third_order_64`, `Mmin_lower_third_64`), 정확한 유리수 계산으로도 대조했습니다(`third_check.py`).

**모든 색칠의 둘째 항 (정리 G, [`SECOND_ORDER.md`](SECOND_ORDER.md) §6, 논문 10절).** 정수 a ≥ 64와 모든 n에 대해(처음에는 a ≥ 32768에서 증명했고, a ≥ 64는 정리 G4에서 따라 나옵니다)

    M_a(n)  ≥  (1 − 1/(2a) − 1/a³) · n²/(8a⁶) − 4n

이고, 연속 모델에서는 1 − 1/(2a) − 1/a³ ≤ 8a²Ĵ_min ≤ 1 − 1/(2a+5)이므로 a(1 − 8a²Ĵ_min) → 1/2입니다. 그래서 추측식은 모든 색칠에서 둘째 항 −1/(2a)까지 맞습니다. 추측값 8a³/D = 1 − 1/(2a) + 1/(2a²) − …과의 남은 차이는 1/a² 차수입니다. 핵심은 문턱을 *균형점* c([0, 2c]의 빨강 질량이 정확히 c인 점)에서 재는 것입니다. 거기서는 모든 결함이 정확히 일차 비용을 내므로, 사다리도 문턱 색칠로의 환원도 필요 없습니다. Lean으로 검증했고(`Asym.J_second_order`, `Jmin_second_bounds`, `Jmin_second_order`, `Mmin_lower_second`; a ≥ 64판 `J_second_order_64`, `Mmin_lower_second_64`), 정확한 유리수 계산으로도 대조했습니다(`balanced_check.py`).

**문턱 부류의 둘째 항 (이전 결과, 논문 9절).** 배수가 아닌 수를 한 문턱으로 칠한 색칠만 보면(배수와 큰 합의 색은 자유), a ≥ 8192에서 연속 문제의 값이 다음을 만족합니다.

    1 − 1/(2a) − 1.001/a²  ≤  8a²Ĵ  (그 부류의 최솟값 ≤ 8a³/D < 1 − 1/(2a) + 1/(2a²)).

그래서 이 부류에서는 추측식의 둘째 항 −1/(2a)까지 맞습니다. 하한, 맞는 상한 1 − 1/(2a+5), 극한 a(1 − 8a²J_min,문턱) → 1/2를 모두 Lean으로 검증했습니다(`threshold_second_order`, `JminThr_bounds`, `JminThr_second_order`). 모든 색칠에 대한 상한도 8a²J_min ≤ 1 − 1/(2a+5)로 좋아졌습니다(`Jmin_upper_second`). 위의 정리 G가 하한을 모든 색칠로 넓힙니다.

**문서.** 전체 증명은 [`PROOF_ASYMPTOTIC.md`](PROOF_ASYMPTOTIC.md)에 있습니다. 영어판은 [`../paper/`](../paper/)의 논문입니다. 증명의 뼈대는 다음과 같습니다.
- 이산 → 연속 환원(보조정리 0): 3차항 상쇄 [u=v=w] = (1−u)(1−v) + w(u+v−1)과 블록 밀도, 오차 3n
- 2색 상쇄 항등식 RR − BB = 2Q − ω
- 안정성(보조정리 S): 반쪽 정사각형 제한과 이탈 보조정리로 초등적으로, η = ε²/16
- 문턱 충전(보조정리 C)
- 반-빨강 판정으로 중간 문턱 배제(보조정리 H)
- "넓게 빨강" 배제(보조정리 R)
- 사다리(보조정리 K)
- 세 경우로 나눈 본 증명
- 둘째 항(정리 G): 균형 항등식, 척도 a에서 한 번의 안정성, 먼 빨강 보조정리
- 셋째 항(정리 G3): 균형점 위로 밀려난 빨강의 비용, 상한은 두-문턱 색칠
- 정확한 값(정리 G4): c 위 빨강의 밀도 1 − 1/a, 빨강 배수를 갚는 W₀, 빨강 꼬리의 삼각형 Fubini, g*의 값. 보조정리 R₂, H₂, F₂로 문턱을 a ≥ 128로, 보조정리 H₃, F₃와 항등식 β(c) = [c, 2c]의 빨강으로 a ≥ 64로 내림

## 엄밀성

| 부분 | 상태 |
|---|---|
| 보조정리 0, S, C, H, R, K, 항등식, 본 증명 | 초등적. 상수까지 적었고(a₀(τ) = max(65536, 800/τ), 이산 오차 4n), 각 단계를 수치로 대조함 |
| 명제 T (둘째 항, 문턱 부류) | 초등적. Lean으로 검증함(하한 `Asym.threshold_second_order`, 맞는 상한 1 − 1/(2a+5)와 극한 `JminThr_bounds`, `JminThr_second_order`). J(g*) = a/D만 기호 계산(형식화 안 함) |
| 정리 G4 (정확한 값, a ≥ 64) | 초등적, 상수 명시. Lean으로 검증함(`Asym.J_exact_64`, `Asym.Jmin_exact_64`, 상한 `Asym.J_star_opt`, 이산판 `Asym.Mmin_lower_exact_64`, 모든 a ≥ 2의 이산 상한 `Asym.Mmin_upper_exact`, 둘을 합친 `Asym.Mmin_exact_64`; 이전 판 a ≥ 32768은 `Asym.J_exact`, a ≥ 128은 `Asym.J_exact_128`). 정확한 유리수 계산으로도 대조함 |
| 정리 G3 (셋째 항) | 초등적, 상수 명시. Lean으로 검증함(`Asym.J_third_order`, 상한 `Asym.J_two_opt`, 이산판 `Asym.Mmin_lower_third`). 정확한 유리수 계산으로도 대조함 |
| 정리 G (둘째 항, 모든 색칠) | 초등적, 상수 명시. Lean으로 검증함(`Asym.J_second_order`, 이산판 `Asym.Mmin_lower_second`). 각 단계를 정확한 유리수 계산으로도 대조함 |
| Lean 4 | 전부 기계 검증함 (`mono-axay-z-asymptotic-lean4`, sorry 없음). 최종 명제는 위의 이산 부등식(`Asym.Mmin_bounds`, `Asym.Mmin_lower_second`, `Asym.Mmin_lower_third`, `Asym.Mmin_lower_exact`)과 Ĵ_min = a/D(`Asym.Jmin_exact`) |

**한계.**
- 정확한 값은 a = 2, 3, 4(저장소 본문)와 a ≥ 64(정리 G4)에서 증명돼 있습니다. 5 ≤ a ≤ 63의 하한은 여전히 열려 있습니다. 64가 어디서 오고 무엇이 있어야 더 내려가는지는 `SECOND_ORDER.md` §8.9–8.10에 있습니다. 이 증명의 바닥은 a = 60 근처입니다. 주 경우의 c ≥ 9/25와 β(c) ≤ c/8이 걸리고, 그 아래에서는 보조정리 S의 오차 2/a가 c ≈ 1/2에 비해 너무 큽니다.
- 상수 65536, 800, 4와 정리 G, G3, G4의 64는 최적이 아닙니다. 독립적인 전문가 검토는 아직 받지 않았습니다.

## 파일

| 파일 | 내용 |
|---|---|
| `PROOF_ASYMPTOTIC.md` | 점근 정리의 전체 증명, 엄밀성 표, Lean 청사진 |
| `asymptotic_checks.py` | 항등식, 보조정리 H의 사슬, 보조정리 R, 보조정리 C의 닫힌 식을 격자 위에서 대조 |
| `log_asymptotic_checks.txt` | 시드 1, 7, 11, 23의 출력 |
| `lemmaC_check.py` | 보조정리 C의 구조 가정 없는 중간 형태(a = 6, 10) |
| `lemmaS_elementary_check.py` | 보조정리 S의 초등적 증명 각 단계(색칠 400개) |
| `log_lemmaS_elementary_check.txt` | 그 출력 |
| `charging.py`, `ratio.py` | 이전 단계의 충전 부등식 (★)과 g*에서의 비율 |
| `stability_test.py` | 이전 단계의 가중 안정성 시험. 점근 정리는 더 약한 안정성(보조정리 S)만 씀 |
| `SECOND_ORDER.md` | 둘째 항: 원천(정확 계산), 명제 T(문턱 부류), 옛 증명의 손실 분해, 모든 색칠에 대한 정리 G(§6), 셋째 항의 정리 G3(§7), 정확한 값의 정리 G4(§8, 문턱 128과 64는 §8.8–8.9) |
| `second_order.py`, `log_second_order.txt` | 경계별 효과와 한 매개변수 가족의 정확 계산, 손실 분해 |
| `threshold_class_check.py`, `log_threshold_class_check.txt` | 명제 T의 부등식 대조 (정확 유리수, 문턱 색칠 10698개) |
| `fuzzy_check.py`, `log_fuzzy_check.txt` | 흐린 경계 실험 (모두 g*보다 나쁨) |
| `balanced_check.py`, `log_balanced_check.txt` | 정리 G: 항등식 (B1), (B3), 증명 사슬의 각 부등식, 최종 하한 (정확 유리수) |
| `third_check.py`, `log_third_check.txt` | 정리 G3: 두-문턱 색칠의 값, 부등식 (R), (P), 명제 G″, 최종 하한 (정확 유리수) |
| `exact_check.py`, `log_exact_check.txt` | 정리 G4: J(g*) = a/D, 기호 항등식, 부등식 (W), (R′), (P′), (H′), 명제 G‴, B, 시험 색칠 1440개에서 J ≥ a/D (정확 유리수) |
| `discrete_upper_check.py`, `log_discrete_upper_check.txt` | 이산 상한: 이산 g*의 정확한 해 개수(a = 2, …, 6)와 `Mmin_upper_exact` 증명의 색칠을 일반 n에서 대조 |
| `threshold_check.py`, `log_threshold_check.txt` | a ≥ 128과 a ≥ 64의 정리 G4: 각 증명에서 a에 의존하는 부등식 전부와 각각이 성립하기 시작하는 a, 무작위 색칠에서 보조정리 R₂, H₂, H₃, 산수 보조정리 (정확 유리수) |

## 실행 (Python 3 + numpy)

    python3 asymptotic_checks.py 1      # 약 1초
    python3 lemmaC_check.py 6         # 수 분
    python3 lemmaS_elementary_check.py   # 약 1초
    python3 charging.py 4
    python3 second_order.py              # 수 초
    python3 threshold_class_check.py 1 2 3 4 5 6 7 8 9 10   # 약 30초
    python3 fuzzy_check.py               # 1초
    python3 balanced_check.py all        # 몇 분
    python3 third_check.py all           # 약 2분
    python3 exact_check.py all           # 약 1분 (sympy 필요)
    python3 threshold_check.py 250       # 1분 이내

## 이전 단계 기록

- **충전 부등식 (★).** 모든 색칠에서 성립합니다.

      Ĵ ≥ (1/a)∫₀^{1/2}[μRR(ζ/a) + 2(1−μ)K] + 2(1−1/a)∫₀^{1/2}(1−q)K.

  이상적 구조에서 1/(4a(2a+1))을 주고, 이것이 보조정리 C의 원형입니다.
- **블록 귀납 "Lemma F"(먼 파랑 우세).** 반-빨강 판정을 쓰는 보조정리 H로 대체했습니다. 더 짧고 상수가 a와 무관합니다.
- **보조정리 S의 콤팩트성 증명.** 약-* 콤팩트성, 밀도점, 원 위의 Macbeath–Kneser 부등식을 썼고 η(ε)를 명시하지 못했습니다. 초등적 증명(η = ε²/16)으로 대체했습니다.
